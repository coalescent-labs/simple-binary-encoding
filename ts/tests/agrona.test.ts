import {
    ByteOrder,
    DefaultMutableDirectBuffer,
    StringBuilder,
    decodeFixedString,
    decodeString,
} from "../../sbe-tool/src/main/resources/ts/agrona.g";

const DOUBLES = [3.25, -0.1, 0, 1e-9, 1e300, -Number.MAX_VALUE, Infinity, NaN];

describe("DefaultMutableDirectBuffer", () => {
    test.each(DOUBLES)("reads back the double %p", (value) => {
        const buffer = new DefaultMutableDirectBuffer(16);
        buffer.putDouble(3, value);
        expect(buffer.getDouble(3)).toBe(value);
        expect(new DataView(buffer.byteArray().buffer).getFloat64(3, true)).toBe(value);
    });

    test("reads back signed integers in both byte orders", () => {
        const buffer = new DefaultMutableDirectBuffer(32);
        for (const order of [ByteOrder.LITTLE_ENDIAN, ByteOrder.BIG_ENDIAN]) {
            buffer.putLong(0, -(2n ** 63n), order);
            buffer.putInt(8, -2, order);
            buffer.putShort(12, -300, order);
            buffer.putByte(14, -1);
            buffer.putFloat(16, 1.5, order);
            expect(buffer.getLong(0, order)).toBe(-(2n ** 63n));
            expect(buffer.getInt(8, order)).toBe(-2);
            expect(buffer.getShort(12, order)).toBe(-300);
            expect(buffer.getByte(14)).toBe(-1);
            expect(buffer.getFloat(16, order)).toBe(1.5);
        }
        expect(buffer.getShort(12, ByteOrder.LITTLE_ENDIAN)).not.toBe(-300);
    });

    test("respects the offset of every kind of source", () => {
        const memory = new Uint8Array(64);
        memory[20] = 7;
        const fromView = new DefaultMutableDirectBuffer();
        fromView.wrap(memory.subarray(16, 48));
        const fromArray = new DefaultMutableDirectBuffer();
        fromArray.wrap(memory, 16, 32);
        const fromMemory = new DefaultMutableDirectBuffer();
        fromMemory.wrap(memory.buffer, 16, 32);
        const fromBuffer = new DefaultMutableDirectBuffer();
        fromBuffer.wrap(fromView, 2, 8);

        for (const buffer of [fromView, fromArray, fromMemory]) {
            expect(buffer.capacity()).toBe(32);
            expect(buffer.getInt(4)).toBe(7);
        }
        expect(fromBuffer.capacity()).toBe(8);
        expect(fromBuffer.getByte(2)).toBe(7);
        fromBuffer.putByte(2, 9);
        expect(memory[20]).toBe(9);
    });

    test("copies bytes between arrays and buffers", () => {
        const buffer = new DefaultMutableDirectBuffer(8);
        buffer.putBytes(1, [9, 1, 2, 3], 1, 3);
        buffer.putBytes(4, new Uint8Array([4, 5]));
        const other = new DefaultMutableDirectBuffer(4);
        buffer.getBytes(1, other, 0, 4);
        expect(Array.from(other.byteArray())).toEqual([1, 2, 3, 4]);
        buffer.putBytes(0, other, 2, 2);
        expect(Array.from(buffer.byteArray())).toEqual([3, 4, 2, 3, 4, 5, 0, 0]);
    });

    test("writes only ASCII characters with putString", () => {
        const buffer = new DefaultMutableDirectBuffer(4);
        buffer.putString(0, "aé€");
        expect(Array.from(buffer.byteArray())).toEqual([97, 63, 63, 0]);
    });

    test("rejects what is out of bounds", () => {
        const buffer = new DefaultMutableDirectBuffer();
        buffer.wrap(new Uint8Array(64), 0, 8);
        expect(() => buffer.getInt(5)).toThrow();
        expect(() => buffer.putLong(1, 0n)).toThrow();
        expect(() => buffer.getByte(-1)).toThrow();
        expect(() => buffer.putBytes(6, [1, 2, 3])).toThrow();
        expect(() => buffer.getBytes(0, new Uint8Array(2), 1, 2)).toThrow();
        expect(() => buffer.wrap(new Uint8Array(4), 2, 4)).toThrow();
        expect(() => buffer.checkLimit(9)).toThrow();
    });
});

test("StringBuilder counts characters", () => {
    const builder = new StringBuilder().append("ab,").append(1n).append(",");
    builder.setLength(builder.length() - 1);
    expect(builder.toString()).toBe("ab,1");
});

test.each([new ArrayBuffer(16), new SharedArrayBuffer(16)])("decodes strings from %p", (memory) => {
    const bytes = new Uint8Array(memory);
    bytes.set(new TextEncoder().encode("Perché"), 2);
    const buffer = new DefaultMutableDirectBuffer();
    buffer.wrap(bytes);
    expect(decodeString(buffer, 2, 7, "UTF-8")).toBe("Perché");
    expect(decodeFixedString(buffer, 2, 14, "UTF-8")).toBe("Perché");
    expect(decodeFixedString(buffer, 2, 4, "UTF-8")).toBe("Perc");
    expect(decodeFixedString(buffer, 12, 4, "UTF-8")).toBe("");
    expect(() => decodeString(buffer, 10, 7, "UTF-8")).toThrow();
});
