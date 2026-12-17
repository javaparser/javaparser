#!/usr/bin/env bash

##
## Generates release notes using GitHub's release notes generator.
## Categories are configured in .github/release.yml (read by GitHub from the target commit, so it must be pushed).
##
## Usage: scripts/generate_changelog.sh [TARGET_REF] [PREVIOUS_TAG] [OUTPUT_FILE] [TAG_NAME]
##   TARGET_REF    Commit/branch the notes are generated for. Must be pushed to the repository. Default: HEAD
##   PREVIOUS_TAG  Start of the range. Default: tag of the latest GitHub release
##   OUTPUT_FILE   Where to write the notes. Default: stdout
##   TAG_NAME      Tag of the release the notes are for. Default: v_snapshot_<short sha>
##                 For snapshots the tag does not exist yet, so the "Full Changelog" link
##                 compares against the commit SHA instead.
##
## The repository is javaparser/javaparser, or $GH_REPO when set (e.g. GH_REPO=me/javaparser to test on a fork).
##
## Requires: git and an authenticated gh.
##

set -euo pipefail

TARGET_REF="${1:-HEAD}"
PREVIOUS_TAG="${2:-}"
OUTPUT_FILE="${3:-}"
TAG_NAME="${4:-}"

REPO="${GH_REPO:-javaparser/javaparser}"

SHA_LONG=$(git rev-parse "$TARGET_REF")
SHA_SHORT=$(git rev-parse --short "$TARGET_REF")

REWRITE_COMPARE_LINK=false
if [ -z "$TAG_NAME" ]; then
  TAG_NAME="v_snapshot_$SHA_SHORT"
  REWRITE_COMPARE_LINK=true
fi

if [ -z "$PREVIOUS_TAG" ]; then
  # Drafts and prereleases are never returned as the latest release.
  if ! PREVIOUS_TAG=$(gh api "repos/$REPO/releases/latest" --jq .tag_name); then
    echo "[JavaParser-ERROR]: Could not get the latest release of $REPO (is gh authenticated?). Exiting." >&2
    exit 1
  fi
fi
if [ -z "$PREVIOUS_TAG" ]; then
  echo "[JavaParser-ERROR]: No previous tag found for $REPO. Exiting." >&2
  exit 1
fi

echo "[JavaParser]: Generating notes for $REPO at $SHA_LONG since $PREVIOUS_TAG" >&2

NOTES=$(gh api "repos/$REPO/releases/generate-notes" \
  -f tag_name="$TAG_NAME" \
  -f target_commitish="$SHA_LONG" \
  -f previous_tag_name="$PREVIOUS_TAG" \
  --jq .body)

# The snapshot tag only exists once the draft is published, so compare against the commit instead.
if $REWRITE_COMPARE_LINK; then
  NOTES=$(printf '%s\n' "$NOTES" | sed "s|\.\.\.${TAG_NAME}\$|...${SHA_LONG}|")
fi

# Turn "* <title> by @<author> in https://github.com/o/r/pull/<n>" into "* [<title> (#<n>)](https://...) by @<author>".
# "New Contributors" lines have no title, so they become "* @<user> made their first contribution in [#<n>](https://...)".
NOTES=$(printf '%s\n' "$NOTES" | awk '
# Backslash-escape [ and ] so they do not end the Markdown link text early.
# Not inside `code spans`: escapes are literal there, and code spans bind tighter than link brackets anyway.
function esc(s,   out, i, c, incode) {
  out = ""; incode = 0
  for (i = 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    if (c == "`") incode = !incode
    out = out ((!incode && (c == "[" || c == "]")) ? "\\" c : c)
  }
  return out
}
/^\* .* in https:\/\/github\.com\/[^\/ ]+\/[^\/ ]+\/pull\/[0-9]+$/ {
  url = $0; sub(/^.* in /, "", url)
  num = url; sub(/^.*\/pull\//, "", num)
  body = substr($0, 3, length($0) - 2 - length(" in " url))
  if (body ~ /^@[^ ]+ made their first contribution$/) {
    print "* " body " in [#" num "](" url ")"
    next
  }
  author = ""
  if (match(body, / by @[^ ]+$/)) {
    author = substr(body, RSTART + 4)
    body = substr(body, 1, RSTART - 1)
  }
  line = "* [" esc(body) " (#" num ")](" url ")"
  if (author != "") line = line " by " author
  print line
  next
}
{ print }')

if [ -n "$OUTPUT_FILE" ]; then
  printf '%s\n' "$NOTES" > "$OUTPUT_FILE"
else
  printf '%s\n' "$NOTES"
fi
