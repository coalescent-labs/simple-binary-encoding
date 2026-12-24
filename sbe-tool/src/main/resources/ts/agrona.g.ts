/* Buffers used by the generated SBE (Simple Binary Encoding) message codecs, after the Java library Agrona. */

export enum ByteOrder
{
    LITTLE_ENDIAN = 0,
    BIG_ENDIAN = 1,
}

export interface Iterator<T>
{
    hasNext(): boolean;
    next(): T;
}

export interface DirectBuffer
{
    /** Makes this buffer a view of (part of) the given one: the bytes are shared, not copied. */
    wrap(buffer: Uint8Array | ArrayBuffer | DirectBuffer, offset?: number, length?: number): void;
    /** The bytes of this buffer, and only those: the array shares the memory of the buffer. */
    byteArray(): Uint8Array;
    capacity(): number;
    checkLimit(limit: number): void;
    boundsCheck(index: number, length: number): void;
    getLong(index: number, byteOrder?: ByteOrder): bigint;
    getInt(index: number, byteOrder?: ByteOrder): number;
    getShort(index: number, byteOrder?: ByteOrder): number;
    /** Signed, as in Java. */
    getByte(index: number): number;
    getDouble(index: number, byteOrder?: ByteOrder): number;
    getFloat(index: number, byteOrder?: ByteOrder): number;
    getBytes(index: number, dst: Uint8Array | MutableDirectBuffer, offset?: number, length?: number): void;
}

export interface MutableDirectBuffer extends DirectBuffer
{
    putLong(index: number, value: bigint, byteOrder?: ByteOrder): void;
    putInt(index: number, value: number, byteOrder?: ByteOrder): void;
    putShort(index: number, value: number, byteOrder?: ByteOrder): void;
    putByte(index: number, value: number): void;
    putDouble(index: number, value: number, byteOrder?: ByteOrder): void;
    putFloat(index: number, value: number, byteOrder?: ByteOrder): void;
    putBytes(index: number, src: number[] | Uint8Array | DirectBuffer, offset?: number, length?: number): void;
    /** Writes an ASCII string: any other character becomes a question mark, as in Java. */
    putString(index: number, value: string): void;
}

export class DefaultMutableDirectBuffer implements MutableDirectBuffer
{
    private _bytes: Uint8Array;
    private _view: DataView;

    public constructor(capacity: number = 0)
    {
        this._bytes = new Uint8Array(capacity);
        this._view = new DataView(this._bytes.buffer);
    }

    public wrap(buffer: Uint8Array | ArrayBuffer | DirectBuffer, offset: number = 0, length?: number): void
    {
        const bytes: Uint8Array = buffer instanceof Uint8Array ? buffer :
            "byteArray" in buffer ? buffer.byteArray() : new Uint8Array(buffer);
        const size: number = length ?? bytes.length - offset;
        checkBounds(offset, size, bytes.length);

        this._bytes = new Uint8Array(bytes.buffer, bytes.byteOffset + offset, size);
        this._view = new DataView(bytes.buffer, bytes.byteOffset + offset, size);
    }

    public byteArray(): Uint8Array
    {
        return this._bytes;
    }

    public capacity(): number
    {
        return this._bytes.length;
    }

    public checkLimit(limit: number): void
    {
        if (limit > this._bytes.length)
        {
            throw new Error("limit=" + limit + " is beyond capacity=" + this._bytes.length);
        }
    }

    public boundsCheck(index: number, length: number): void
    {
        checkBounds(index, length, this._bytes.length);
    }

    public getLong(index: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): bigint
    {
        return this._view.getBigInt64(index, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public putLong(index: number, value: bigint, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): void
    {
        this._view.setBigInt64(index, value, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public getInt(index: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): number
    {
        return this._view.getInt32(index, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public putInt(index: number, value: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): void
    {
        this._view.setInt32(index, value, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public getShort(index: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): number
    {
        return this._view.getInt16(index, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public putShort(index: number, value: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): void
    {
        this._view.setInt16(index, value, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public getByte(index: number): number
    {
        return this._view.getInt8(index);
    }

    public putByte(index: number, value: number): void
    {
        this._view.setInt8(index, value);
    }

    public getDouble(index: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): number
    {
        return this._view.getFloat64(index, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public putDouble(index: number, value: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): void
    {
        this._view.setFloat64(index, value, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public getFloat(index: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): number
    {
        return this._view.getFloat32(index, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public putFloat(index: number, value: number, byteOrder: ByteOrder = ByteOrder.LITTLE_ENDIAN): void
    {
        this._view.setFloat32(index, value, byteOrder === ByteOrder.LITTLE_ENDIAN);
    }

    public getBytes(index: number, dst: Uint8Array | MutableDirectBuffer, offset: number = 0, length?: number): void
    {
        const target: Uint8Array = dst instanceof Uint8Array ? dst : dst.byteArray();
        const size: number = length ?? target.length - offset;
        checkBounds(index, size, this._bytes.length);
        checkBounds(offset, size, target.length);

        target.set(this._bytes.subarray(index, index + size), offset);
    }

    public putBytes(
        index: number, src: number[] | Uint8Array | DirectBuffer, offset: number = 0, length?: number): void
    {
        const source: number[] | Uint8Array = src instanceof Uint8Array || Array.isArray(src) ? src : src.byteArray();
        const size: number = length ?? source.length - offset;
        checkBounds(index, size, this._bytes.length);
        checkBounds(offset, size, source.length);

        this._bytes.set(
            Array.isArray(source) ? source.slice(offset, offset + size) : source.subarray(offset, offset + size),
            index);
    }

    public putString(index: number, value: string): void
    {
        checkBounds(index, value.length, this._bytes.length);
        for (let i = 0; i < value.length; i++)
        {
            const code: number = value.charCodeAt(i);
            this._bytes[index + i] = code > 127 ? 63 : code;
        }
    }
}

export class StringBuilder
{
    private _value: string = "";

    public append(value: string | number | bigint | boolean | object): StringBuilder
    {
        this._value += value.toString();
        return this;
    }

    public length(): number
    {
        return this._value.length;
    }

    /** Shortens the text to the given number of characters. */
    public setLength(length: number): void
    {
        checkBounds(0, length, this._value.length);
        this._value = this._value.substring(0, length);
    }

    public toString(): string
    {
        return this._value;
    }
}

const DECODERS: Map<string, TextDecoder> = new Map();

/** Reads a string of the given length in bytes. */
export function decodeString(buffer: DirectBuffer, index: number, length: number, charset: string): string
{
    buffer.boundsCheck(index, length);
    return decodeBytes(buffer.byteArray().subarray(index, index + length), charset);
}

/** Reads a string from a field of the given size: the string ends at the first zero, if there is one. */
export function decodeFixedString(buffer: DirectBuffer, index: number, size: number, charset: string): string
{
    buffer.boundsCheck(index, size);
    const bytes: Uint8Array = buffer.byteArray().subarray(index, index + size);
    const end: number = bytes.indexOf(0);
    return decodeBytes(end < 0 ? bytes : bytes.subarray(0, end), charset);
}

function decodeBytes(bytes: Uint8Array, charset: string): string
{
    let decoder: TextDecoder | undefined = DECODERS.get(charset);
    if (decoder === undefined)
    {
        decoder = new TextDecoder(charset);
        DECODERS.set(charset, decoder);
    }
    // Browsers do not decode shared memory, which needs a copy.
    return decoder.decode(bytes.buffer instanceof ArrayBuffer ? bytes : bytes.slice());
}

function checkBounds(index: number, length: number, capacity: number): void
{
    if (index < 0 || length < 0 || index + length > capacity)
    {
        throw new Error("index=" + index + " length=" + length + " capacity=" + capacity);
    }
}
