/*
 * Copyright (C) 2013-2026 The JavaParser Team.
 *
 * This file is part of JavaParser.
 *
 * JavaParser can be used either under the terms of
 * a) the GNU Lesser General Public License as published by
 *     the Free Software Foundation, either version 3 of the License, or
 *     (at your option) any later version.
 * b) the terms of the Apache License
 *
 * You should have received a copy of both licenses in LICENCE.LGPL and
 * LICENCE.APACHE. Please refer to those files for details.
 *
 * JavaParser is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 */

package com.github.javaparser.issues;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.github.javaparser.Position;
import com.github.javaparser.Range;
import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.stmt.TryStmt;
import com.github.javaparser.ast.type.Type;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

public class Issue5314Test {

    /**
     * The catch parameter covers its modifiers, its type and its identifier (JLS 14.20),
     * so its range must start at the first token of its type when there is no modifier.
     * Before the fix, a qualified type made the range start at the type's last segment,
     * which is outside the type's own range and makes the type a phantom node.
     * A modifier or an annotation before the type is the already-correct control case.
     */
    @ParameterizedTest
    @ValueSource(
            strings = {
                "try { } catch (java.util.NoSuchElementException e) { }",
                "try { } catch (NoSuchElementException e) { }",
                "try { } catch (java.io.IOException | RuntimeException e) { }",
                "try { } catch (IllegalStateException | java.io.IOException e) { }",
                "try { } catch (final java.util.NoSuchElementException e) { }"
            })
    public void catchParameterRangeStartsAtFirstTokenOfType(String code) {
        TryStmt tryStmt = StaticJavaParser.parseStatement(code).asTryStmt();
        Parameter parameter = tryStmt.getCatchClauses().get(0).getParameter();

        Range parameterRange =
                parameter.getRange().orElseThrow(() -> new AssertionError("parameter has no range: " + code));
        Type parameterType = parameter.getType();

        assertEquals(
                new Position(1, 16),
                parameterRange.begin,
                "Parameter should start at its first token after \"catch (\": " + code);
        assertTrue(
                parameterRange.contains(
                        parameterType.getRange().orElseThrow(() -> new AssertionError("type has no range: " + code))),
                "Parameter range should contain its type's range: " + code);
        assertFalse(parameterType.isPhantom(), "The type of a catch parameter must not be a phantom node: " + code);
    }
}
