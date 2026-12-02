pub const PB: u32 = 12;

pub struct Enc {
    low: u128,
    range: u64,
    cache: u32,
    pend: u64,
    pub out: Vec<u8>,
}

impl Enc {
    pub fn new() -> Self {
        Self { low: 0, range: u64::MAX, cache: 0, pend: 1, out: vec![] }
    }

    #[inline]
    pub fn bit(&mut self, p: u32, b: u32) {
        let bound = (self.range >> PB) * p as u64;
        if b != 0 {
            self.range = bound;
        } else {
            self.low += bound as u128;
            self.range -= bound;
        }
        if self.range < 1 << 32 {
            self.range <<= 32;
            self.shift();
        }
    }

    fn shift(&mut self) {
        if (self.low as u64) < 0xffff_ffff_0000_0000 || self.low >> 64 != 0 {
            let (carry, mut t) = ((self.low >> 64) as u32, self.cache);
            while self.pend > 0 {
                self.out.extend_from_slice(&t.wrapping_add(carry).to_le_bytes());
                t = u32::MAX;
                self.pend -= 1;
            }
            self.cache = (self.low >> 32) as u32;
        }
        self.pend += 1;
        self.low = (self.low & 0xffff_ffff) << 32;
    }

    pub fn finish(mut self) -> Vec<u8> {
        (0..3).for_each(|_| self.shift());
        self.out
    }
}

pub struct Dec<'a> {
    code: u64,
    range: u64,
    src: &'a [u8],
    at: usize,
}

impl<'a> Dec<'a> {
    pub fn new(src: &'a [u8]) -> Self {
        let mut d = Self { code: 0, range: u64::MAX, src, at: 4 };
        (0..2).for_each(|_| d.code = d.code << 32 | d.next());
        d
    }

    #[inline]
    fn next(&mut self) -> u64 {
        let w = self.src.get(self.at..self.at + 4).map_or(0, |s| u32::from_le_bytes(s.try_into().unwrap()));
        self.at += 4;
        w as u64
    }

    #[inline]
    pub fn bit(&mut self, p: u32) -> u32 {
        let bound = (self.range >> PB) * p as u64;
        let one = (self.code < bound) as u64;
        let m = one.wrapping_neg();
        self.code -= bound & !m;
        self.range = (bound & m) | (self.range - bound) & !m;
        if self.range < 1 << 32 {
            self.range <<= 32;
            self.code = self.code << 32 | self.next();
        }
        one as u32
    }
}
