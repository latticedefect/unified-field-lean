/-- A right inverse of the mask basis `rmMasksF`: `Gm rmMasksF * rmR = 1`. -/
def rmR : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem rm_R : Gm rmMasksF * rmR = 1 := by decide +kernel

theorem rm_w8_0 : countR (isW8 rmMasksF) 12 0 = 108 := by decide +kernel
theorem rm_w8_1 : countR (isW8 rmMasksF) 12 4096 = 64 := by decide +kernel
theorem rm_w8_2 : countR (isW8 rmMasksF) 12 8192 = 64 := by decide +kernel
theorem rm_w8_3 : countR (isW8 rmMasksF) 12 12288 = 0 := by decide +kernel
theorem rm_w8_4 : countR (isW8 rmMasksF) 12 16384 = 32 := by decide +kernel
theorem rm_w8_5 : countR (isW8 rmMasksF) 12 20480 = 32 := by decide +kernel
theorem rm_w8_6 : countR (isW8 rmMasksF) 12 24576 = 32 := by decide +kernel
theorem rm_w8_7 : countR (isW8 rmMasksF) 12 28672 = 32 := by decide +kernel
theorem rm_w8_8 : countR (isW8 rmMasksF) 12 32768 = 32 := by decide +kernel
theorem rm_w8_9 : countR (isW8 rmMasksF) 12 36864 = 32 := by decide +kernel
theorem rm_w8_10 : countR (isW8 rmMasksF) 12 40960 = 32 := by decide +kernel
theorem rm_w8_11 : countR (isW8 rmMasksF) 12 45056 = 32 := by decide +kernel
theorem rm_w8_12 : countR (isW8 rmMasksF) 12 49152 = 32 := by decide +kernel
theorem rm_w8_13 : countR (isW8 rmMasksF) 12 53248 = 32 := by decide +kernel
theorem rm_w8_14 : countR (isW8 rmMasksF) 12 57344 = 32 := by decide +kernel
theorem rm_w8_15 : countR (isW8 rmMasksF) 12 61440 = 32 := by decide +kernel

-- chunks [108, 64, 64, 0, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32] sum 620

/-- A right inverse of the mask basis `qrBasisF`: `Gm qrBasisF * qrR = 1`. -/
def qrR : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1;
    1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1;
    1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1;
    0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0;
    1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0;
    1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0;
    0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1;
    1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1;
    0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem qr_R : Gm qrBasisF * qrR = 1 := by decide +kernel

theorem qr_w8_0 : countR (isW8 qrBasisF) 12 0 = 53 := by decide +kernel
theorem qr_w8_1 : countR (isW8 qrBasisF) 12 4096 = 58 := by decide +kernel
theorem qr_w8_2 : countR (isW8 qrBasisF) 12 8192 = 60 := by decide +kernel
theorem qr_w8_3 : countR (isW8 qrBasisF) 12 12288 = 54 := by decide +kernel
theorem qr_w8_4 : countR (isW8 qrBasisF) 12 16384 = 60 := by decide +kernel
theorem qr_w8_5 : countR (isW8 qrBasisF) 12 20480 = 66 := by decide +kernel
theorem qr_w8_6 : countR (isW8 qrBasisF) 12 24576 = 56 := by decide +kernel
theorem qr_w8_7 : countR (isW8 qrBasisF) 12 28672 = 58 := by decide +kernel
theorem qr_w8_8 : countR (isW8 qrBasisF) 12 32768 = 23 := by decide +kernel
theorem qr_w8_9 : countR (isW8 qrBasisF) 12 36864 = 18 := by decide +kernel
theorem qr_w8_10 : countR (isW8 qrBasisF) 12 40960 = 20 := by decide +kernel
theorem qr_w8_11 : countR (isW8 qrBasisF) 12 45056 = 14 := by decide +kernel
theorem qr_w8_12 : countR (isW8 qrBasisF) 12 49152 = 20 := by decide +kernel
theorem qr_w8_13 : countR (isW8 qrBasisF) 12 53248 = 26 := by decide +kernel
theorem qr_w8_14 : countR (isW8 qrBasisF) 12 57344 = 16 := by decide +kernel
theorem qr_w8_15 : countR (isW8 qrBasisF) 12 61440 = 18 := by decide +kernel

-- chunks [53, 58, 60, 54, 60, 66, 56, 58, 23, 18, 20, 14, 20, 26, 16, 18] sum 620

