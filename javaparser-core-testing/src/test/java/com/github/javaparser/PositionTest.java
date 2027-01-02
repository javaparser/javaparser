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

package com.github.javaparser;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Test;

public class PositionTest {

    @Test
    public void testOrIfInvalid() {
        Position p1 = new Position(1, 1);
        Position p2 = new Position(2, 2);

        assertEquals(p1, p1.orIfInvalid(p2));

        Position invalid = new Position(0, 0);
        Position invalid2 = new Position(0, 1);

        assertEquals(p1, invalid.orIfInvalid(p1));
        assertEquals(invalid2, invalid2.orIfInvalid(invalid));
    }

    @Test
    public void testPositionTransformations() {
        Position position = new Position(2, 3);

        assertEquals(new Position(2, 8), position.withColumn(8));
        assertEquals(new Position(4, 3), position.withLine(4));
        assertEquals(new Position(2, 7), position.right(4));
        assertEquals(new Position(3, Position.FIRST_COLUMN), position.nextLine());
        assertEquals(new Position(1, 1), Position.HOME);
    }

    @Test
    public void testValidity() {
        assertTrue(Position.HOME.valid());
        assertFalse(new Position(0, 1).valid());
        assertFalse(new Position(1, 0).valid());
        assertTrue(new Position(Position.ABSOLUTE_BEGIN_LINE, 0).valid());
        assertTrue(new Position(Position.ABSOLUTE_END_LINE, 0).valid());
    }

    @Test
    public void testComparisons() {
        Position position = new Position(2, 3);
        Position sameLineBefore = new Position(2, 2);
        Position sameLineAfter = new Position(2, 4);
        Position previousLine = new Position(1, 100);
        Position nextLine = new Position(3, 1);

        assertTrue(position.isAfter(sameLineBefore));
        assertTrue(position.isAfter(previousLine));
        assertTrue(position.isAfterOrEqual(position));
        assertTrue(position.isBefore(sameLineAfter));
        assertTrue(position.isBefore(nextLine));
        assertTrue(position.isBeforeOrEqual(position));

        assertTrue(position.compareTo(sameLineBefore) > 0);
        assertTrue(position.compareTo(sameLineAfter) < 0);
        assertEquals(0, position.compareTo(new Position(2, 3)));
    }

    @Test
    public void testEqualityAndStringRepresentation() {
        Position position = new Position(2, 3);
        Position equalPosition = new Position(2, 3);

        assertEquals(position, equalPosition);
        assertEquals(position.hashCode(), equalPosition.hashCode());
        assertNotEquals(position, new Position(2, 4));
        assertNotEquals(position, null);
        assertEquals("(line 2,col 3)", position.toString());
    }

    @Test
    public void testPositionExceptionFormat() {
        IllegalArgumentException thrown1 =
                Assertions.assertThrows(IllegalArgumentException.class, () -> new Position(-10, 1));

        assertEquals("Can't position at line -10", thrown1.getMessage());

        IllegalArgumentException thrown2 =
                Assertions.assertThrows(IllegalArgumentException.class, () -> new Position(1, -10));

        assertEquals("Can't position at column -10", thrown2.getMessage());
    }
}
