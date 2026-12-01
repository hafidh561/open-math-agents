import OMAStatements.S_mo_408235
import Mathlib

open OMA.S_mo_408235

def tab : List (List ℕ) := [[1, 4, 9, 16, 25], [3, 8, 15, 24], [7, 14, 23], [1, 6, 13, 22], [5, 12, 21, 32], [4, 11, 20, 31], [3, 10, 19, 30], [2, 9, 18, 29], [1, 17, 28], [7, 16, 27], [6, 15, 26], [5, 14, 25], [4, 13, 24], [3, 12, 23], [2, 11, 22], [1, 10, 21], [9, 20], [8, 19, 32], [7, 31], [6, 17, 30], [5, 16, 29], [4, 15, 28], [3, 14, 27], [2, 13, 26], [1, 12, 25], [11, 24], [10, 23], [9, 22], [8, 21], [7, 20], [6, 19], [5, 18], [4, 17]]

def nb (x : ℕ) : List ℕ := tab.getD x []

def Bv : Fin 32 → ℕ := ![32, 4, 21, 28, 8, 1, 15, 10, 26, 23, 2, 14, 22, 27, 9, 16, 20, 29, 7, 18, 31, 5, 11, 25, 24, 12, 13, 3, 6, 30, 19, 17]

def Bv2 : Fin 32 → ℕ := ![32, 17, 19, 30, 6, 3, 13, 12, 24, 25, 11, 5, 31, 18, 7, 29, 20, 16, 9, 27, 22, 14, 2, 23, 26, 10, 15, 1, 8, 28, 21, 4]

def q (x y : ℕ) : Bool := decide (x ≠ y)

def LK31 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : ℕ) : Bool :=
  (nb a30).all (fun a31 => !(q a31 a0 && q a31 a1 && q a31 a2 && q a31 a3 && q a31 a4 && q a31 a5 && q a31 a6 && q a31 a7 && q a31 a8 && q a31 a9 && q a31 a10 && q a31 a11 && q a31 a12 && q a31 a13 && q a31 a14 && q a31 a15 && q a31 a16 && q a31 a17 && q a31 a18 && q a31 a19 && q a31 a20 && q a31 a21 && q a31 a22 && q a31 a23 && q a31 a24 && q a31 a25 && q a31 a26 && q a31 a27 && q a31 a28 && q a31 a29 && q a31 a30) || (!(decide (IsSquare (a31 + a0))) || decide ((![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] : Fin 32 → ℕ) = Bv ∨ (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] : Fin 32 → ℕ) = Bv2)))

def LK30 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : ℕ) : Bool :=
  (nb a29).all (fun a30 => !(q a30 a0 && q a30 a1 && q a30 a2 && q a30 a3 && q a30 a4 && q a30 a5 && q a30 a6 && q a30 a7 && q a30 a8 && q a30 a9 && q a30 a10 && q a30 a11 && q a30 a12 && q a30 a13 && q a30 a14 && q a30 a15 && q a30 a16 && q a30 a17 && q a30 a18 && q a30 a19 && q a30 a20 && q a30 a21 && q a30 a22 && q a30 a23 && q a30 a24 && q a30 a25 && q a30 a26 && q a30 a27 && q a30 a28 && q a30 a29) || LK31 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30)

def LK29 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : ℕ) : Bool :=
  (nb a28).all (fun a29 => !(q a29 a0 && q a29 a1 && q a29 a2 && q a29 a3 && q a29 a4 && q a29 a5 && q a29 a6 && q a29 a7 && q a29 a8 && q a29 a9 && q a29 a10 && q a29 a11 && q a29 a12 && q a29 a13 && q a29 a14 && q a29 a15 && q a29 a16 && q a29 a17 && q a29 a18 && q a29 a19 && q a29 a20 && q a29 a21 && q a29 a22 && q a29 a23 && q a29 a24 && q a29 a25 && q a29 a26 && q a29 a27 && q a29 a28) || LK30 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29)

def LK28 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 : ℕ) : Bool :=
  (nb a27).all (fun a28 => !(q a28 a0 && q a28 a1 && q a28 a2 && q a28 a3 && q a28 a4 && q a28 a5 && q a28 a6 && q a28 a7 && q a28 a8 && q a28 a9 && q a28 a10 && q a28 a11 && q a28 a12 && q a28 a13 && q a28 a14 && q a28 a15 && q a28 a16 && q a28 a17 && q a28 a18 && q a28 a19 && q a28 a20 && q a28 a21 && q a28 a22 && q a28 a23 && q a28 a24 && q a28 a25 && q a28 a26 && q a28 a27) || LK29 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28)

def LK27 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℕ) : Bool :=
  (nb a26).all (fun a27 => !(q a27 a0 && q a27 a1 && q a27 a2 && q a27 a3 && q a27 a4 && q a27 a5 && q a27 a6 && q a27 a7 && q a27 a8 && q a27 a9 && q a27 a10 && q a27 a11 && q a27 a12 && q a27 a13 && q a27 a14 && q a27 a15 && q a27 a16 && q a27 a17 && q a27 a18 && q a27 a19 && q a27 a20 && q a27 a21 && q a27 a22 && q a27 a23 && q a27 a24 && q a27 a25 && q a27 a26) || LK28 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27)

def LK26 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 : ℕ) : Bool :=
  (nb a25).all (fun a26 => !(q a26 a0 && q a26 a1 && q a26 a2 && q a26 a3 && q a26 a4 && q a26 a5 && q a26 a6 && q a26 a7 && q a26 a8 && q a26 a9 && q a26 a10 && q a26 a11 && q a26 a12 && q a26 a13 && q a26 a14 && q a26 a15 && q a26 a16 && q a26 a17 && q a26 a18 && q a26 a19 && q a26 a20 && q a26 a21 && q a26 a22 && q a26 a23 && q a26 a24 && q a26 a25) || LK27 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26)

def LK25 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : ℕ) : Bool :=
  (nb a24).all (fun a25 => !(q a25 a0 && q a25 a1 && q a25 a2 && q a25 a3 && q a25 a4 && q a25 a5 && q a25 a6 && q a25 a7 && q a25 a8 && q a25 a9 && q a25 a10 && q a25 a11 && q a25 a12 && q a25 a13 && q a25 a14 && q a25 a15 && q a25 a16 && q a25 a17 && q a25 a18 && q a25 a19 && q a25 a20 && q a25 a21 && q a25 a22 && q a25 a23 && q a25 a24) || LK26 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25)

def LK24 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℕ) : Bool :=
  (nb a23).all (fun a24 => !(q a24 a0 && q a24 a1 && q a24 a2 && q a24 a3 && q a24 a4 && q a24 a5 && q a24 a6 && q a24 a7 && q a24 a8 && q a24 a9 && q a24 a10 && q a24 a11 && q a24 a12 && q a24 a13 && q a24 a14 && q a24 a15 && q a24 a16 && q a24 a17 && q a24 a18 && q a24 a19 && q a24 a20 && q a24 a21 && q a24 a22 && q a24 a23) || LK25 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24)

def LK23 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℕ) : Bool :=
  (nb a22).all (fun a23 => !(q a23 a0 && q a23 a1 && q a23 a2 && q a23 a3 && q a23 a4 && q a23 a5 && q a23 a6 && q a23 a7 && q a23 a8 && q a23 a9 && q a23 a10 && q a23 a11 && q a23 a12 && q a23 a13 && q a23 a14 && q a23 a15 && q a23 a16 && q a23 a17 && q a23 a18 && q a23 a19 && q a23 a20 && q a23 a21 && q a23 a22) || LK24 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23)

def LK22 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : ℕ) : Bool :=
  (nb a21).all (fun a22 => !(q a22 a0 && q a22 a1 && q a22 a2 && q a22 a3 && q a22 a4 && q a22 a5 && q a22 a6 && q a22 a7 && q a22 a8 && q a22 a9 && q a22 a10 && q a22 a11 && q a22 a12 && q a22 a13 && q a22 a14 && q a22 a15 && q a22 a16 && q a22 a17 && q a22 a18 && q a22 a19 && q a22 a20 && q a22 a21) || LK23 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22)

def LK21 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℕ) : Bool :=
  (nb a20).all (fun a21 => !(q a21 a0 && q a21 a1 && q a21 a2 && q a21 a3 && q a21 a4 && q a21 a5 && q a21 a6 && q a21 a7 && q a21 a8 && q a21 a9 && q a21 a10 && q a21 a11 && q a21 a12 && q a21 a13 && q a21 a14 && q a21 a15 && q a21 a16 && q a21 a17 && q a21 a18 && q a21 a19 && q a21 a20) || LK22 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21)

def LK20 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : ℕ) : Bool :=
  (nb a19).all (fun a20 => !(q a20 a0 && q a20 a1 && q a20 a2 && q a20 a3 && q a20 a4 && q a20 a5 && q a20 a6 && q a20 a7 && q a20 a8 && q a20 a9 && q a20 a10 && q a20 a11 && q a20 a12 && q a20 a13 && q a20 a14 && q a20 a15 && q a20 a16 && q a20 a17 && q a20 a18 && q a20 a19) || LK21 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20)

def LK19 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ) : Bool :=
  (nb a18).all (fun a19 => !(q a19 a0 && q a19 a1 && q a19 a2 && q a19 a3 && q a19 a4 && q a19 a5 && q a19 a6 && q a19 a7 && q a19 a8 && q a19 a9 && q a19 a10 && q a19 a11 && q a19 a12 && q a19 a13 && q a19 a14 && q a19 a15 && q a19 a16 && q a19 a17 && q a19 a18) || LK20 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19)

def LK18 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ) : Bool :=
  (nb a17).all (fun a18 => !(q a18 a0 && q a18 a1 && q a18 a2 && q a18 a3 && q a18 a4 && q a18 a5 && q a18 a6 && q a18 a7 && q a18 a8 && q a18 a9 && q a18 a10 && q a18 a11 && q a18 a12 && q a18 a13 && q a18 a14 && q a18 a15 && q a18 a16 && q a18 a17) || LK19 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18)

def LK17 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ) : Bool :=
  (nb a16).all (fun a17 => !(q a17 a0 && q a17 a1 && q a17 a2 && q a17 a3 && q a17 a4 && q a17 a5 && q a17 a6 && q a17 a7 && q a17 a8 && q a17 a9 && q a17 a10 && q a17 a11 && q a17 a12 && q a17 a13 && q a17 a14 && q a17 a15 && q a17 a16) || LK18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)

def LK16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) : Bool :=
  (nb a15).all (fun a16 => !(q a16 a0 && q a16 a1 && q a16 a2 && q a16 a3 && q a16 a4 && q a16 a5 && q a16 a6 && q a16 a7 && q a16 a8 && q a16 a9 && q a16 a10 && q a16 a11 && q a16 a12 && q a16 a13 && q a16 a14 && q a16 a15) || LK17 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16)

def LK15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) : Bool :=
  (nb a14).all (fun a15 => !(q a15 a0 && q a15 a1 && q a15 a2 && q a15 a3 && q a15 a4 && q a15 a5 && q a15 a6 && q a15 a7 && q a15 a8 && q a15 a9 && q a15 a10 && q a15 a11 && q a15 a12 && q a15 a13 && q a15 a14) || LK16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)

def LK14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) : Bool :=
  (nb a13).all (fun a14 => !(q a14 a0 && q a14 a1 && q a14 a2 && q a14 a3 && q a14 a4 && q a14 a5 && q a14 a6 && q a14 a7 && q a14 a8 && q a14 a9 && q a14 a10 && q a14 a11 && q a14 a12 && q a14 a13) || LK15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)

def LK13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) : Bool :=
  (nb a12).all (fun a13 => !(q a13 a0 && q a13 a1 && q a13 a2 && q a13 a3 && q a13 a4 && q a13 a5 && q a13 a6 && q a13 a7 && q a13 a8 && q a13 a9 && q a13 a10 && q a13 a11 && q a13 a12) || LK14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)

def LK12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) : Bool :=
  (nb a11).all (fun a12 => !(q a12 a0 && q a12 a1 && q a12 a2 && q a12 a3 && q a12 a4 && q a12 a5 && q a12 a6 && q a12 a7 && q a12 a8 && q a12 a9 && q a12 a10 && q a12 a11) || LK13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)

def LK11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) : Bool :=
  (nb a10).all (fun a11 => !(q a11 a0 && q a11 a1 && q a11 a2 && q a11 a3 && q a11 a4 && q a11 a5 && q a11 a6 && q a11 a7 && q a11 a8 && q a11 a9 && q a11 a10) || LK12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)

def LK10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ) : Bool :=
  (nb a9).all (fun a10 => !(q a10 a0 && q a10 a1 && q a10 a2 && q a10 a3 && q a10 a4 && q a10 a5 && q a10 a6 && q a10 a7 && q a10 a8 && q a10 a9) || LK11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)

def LK9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) : Bool :=
  (nb a8).all (fun a9 => !(q a9 a0 && q a9 a1 && q a9 a2 && q a9 a3 && q a9 a4 && q a9 a5 && q a9 a6 && q a9 a7 && q a9 a8) || LK10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)

def LK8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : Bool :=
  (nb a7).all (fun a8 => !(q a8 a0 && q a8 a1 && q a8 a2 && q a8 a3 && q a8 a4 && q a8 a5 && q a8 a6 && q a8 a7) || LK9 a0 a1 a2 a3 a4 a5 a6 a7 a8)

def LK7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Bool :=
  (nb a6).all (fun a7 => !(q a7 a0 && q a7 a1 && q a7 a2 && q a7 a3 && q a7 a4 && q a7 a5 && q a7 a6) || LK8 a0 a1 a2 a3 a4 a5 a6 a7)

def LK6 (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  (nb a5).all (fun a6 => !(q a6 a0 && q a6 a1 && q a6 a2 && q a6 a3 && q a6 a4 && q a6 a5) || LK7 a0 a1 a2 a3 a4 a5 a6)

def LK5 (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  (nb a4).all (fun a5 => !(q a5 a0 && q a5 a1 && q a5 a2 && q a5 a3 && q a5 a4) || LK6 a0 a1 a2 a3 a4 a5)

def LK4 (a0 a1 a2 a3 : ℕ) : Bool :=
  (nb a3).all (fun a4 => !(q a4 a0 && q a4 a1 && q a4 a2 && q a4 a3) || LK5 a0 a1 a2 a3 a4)

def LK3 (a0 a1 a2 : ℕ) : Bool :=
  (nb a2).all (fun a3 => !(q a3 a0 && q a3 a1 && q a3 a2) || LK4 a0 a1 a2 a3)

def LK2 (a0 a1 : ℕ) : Bool :=
  (nb a1).all (fun a2 => !(q a2 a0 && q a2 a1) || LK3 a0 a1 a2)

def LK1 (a0 : ℕ) : Bool :=
  (nb a0).all (fun a1 => !(q a1 a0) || LK2 a0 a1)

lemma top : LK1 32 = true := by decide +kernel

lemma memF : ∀ x y : Fin 33, 1 ≤ (y : ℕ) → (x : ℕ) ≠ y → IsSquare ((x : ℕ) + y) →
    (y : ℕ) ∈ nb x := by
  decide +kernel

lemma mem (x y : ℕ) (hx : x ≤ 32) (hy1 : 1 ≤ y) (hy : y ≤ 32) (hne : x ≠ y)
    (hs : IsSquare (x + y)) : y ∈ nb x :=
  memF ⟨x, by omega⟩ ⟨y, by omega⟩ hy1 hne hs

lemma hB2 : ∀ k : Fin 32, Bv2 k = Bv (-k) := by decide +kernel

lemma SK1 (a0 : ℕ) (h : LK1 a0 = true)
    (a1 : ℕ) (hm : a1 ∈ nb a0) (h0 : a1 ≠ a0) :
    LK2 a0 a1 = true := by
  unfold LK1 at h
  rw [List.all_eq_true] at h
  have hh := h a1 hm
  simp only [q, h0, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK2 (a0 a1 : ℕ) (h : LK2 a0 a1 = true)
    (a2 : ℕ) (hm : a2 ∈ nb a1) (h0 : a2 ≠ a0) (h1 : a2 ≠ a1) :
    LK3 a0 a1 a2 = true := by
  unfold LK2 at h
  rw [List.all_eq_true] at h
  have hh := h a2 hm
  simp only [q, h0, h1, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK3 (a0 a1 a2 : ℕ) (h : LK3 a0 a1 a2 = true)
    (a3 : ℕ) (hm : a3 ∈ nb a2) (h0 : a3 ≠ a0) (h1 : a3 ≠ a1) (h2 : a3 ≠ a2) :
    LK4 a0 a1 a2 a3 = true := by
  unfold LK3 at h
  rw [List.all_eq_true] at h
  have hh := h a3 hm
  simp only [q, h0, h1, h2, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK4 (a0 a1 a2 a3 : ℕ) (h : LK4 a0 a1 a2 a3 = true)
    (a4 : ℕ) (hm : a4 ∈ nb a3) (h0 : a4 ≠ a0) (h1 : a4 ≠ a1) (h2 : a4 ≠ a2) (h3 : a4 ≠ a3) :
    LK5 a0 a1 a2 a3 a4 = true := by
  unfold LK4 at h
  rw [List.all_eq_true] at h
  have hh := h a4 hm
  simp only [q, h0, h1, h2, h3, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK5 (a0 a1 a2 a3 a4 : ℕ) (h : LK5 a0 a1 a2 a3 a4 = true)
    (a5 : ℕ) (hm : a5 ∈ nb a4) (h0 : a5 ≠ a0) (h1 : a5 ≠ a1) (h2 : a5 ≠ a2) (h3 : a5 ≠ a3) (h4 : a5 ≠ a4) :
    LK6 a0 a1 a2 a3 a4 a5 = true := by
  unfold LK5 at h
  rw [List.all_eq_true] at h
  have hh := h a5 hm
  simp only [q, h0, h1, h2, h3, h4, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK6 (a0 a1 a2 a3 a4 a5 : ℕ) (h : LK6 a0 a1 a2 a3 a4 a5 = true)
    (a6 : ℕ) (hm : a6 ∈ nb a5) (h0 : a6 ≠ a0) (h1 : a6 ≠ a1) (h2 : a6 ≠ a2) (h3 : a6 ≠ a3) (h4 : a6 ≠ a4) (h5 : a6 ≠ a5) :
    LK7 a0 a1 a2 a3 a4 a5 a6 = true := by
  unfold LK6 at h
  rw [List.all_eq_true] at h
  have hh := h a6 hm
  simp only [q, h0, h1, h2, h3, h4, h5, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) (h : LK7 a0 a1 a2 a3 a4 a5 a6 = true)
    (a7 : ℕ) (hm : a7 ∈ nb a6) (h0 : a7 ≠ a0) (h1 : a7 ≠ a1) (h2 : a7 ≠ a2) (h3 : a7 ≠ a3) (h4 : a7 ≠ a4) (h5 : a7 ≠ a5) (h6 : a7 ≠ a6) :
    LK8 a0 a1 a2 a3 a4 a5 a6 a7 = true := by
  unfold LK7 at h
  rw [List.all_eq_true] at h
  have hh := h a7 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (h : LK8 a0 a1 a2 a3 a4 a5 a6 a7 = true)
    (a8 : ℕ) (hm : a8 ∈ nb a7) (h0 : a8 ≠ a0) (h1 : a8 ≠ a1) (h2 : a8 ≠ a2) (h3 : a8 ≠ a3) (h4 : a8 ≠ a4) (h5 : a8 ≠ a5) (h6 : a8 ≠ a6) (h7 : a8 ≠ a7) :
    LK9 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true := by
  unfold LK8 at h
  rw [List.all_eq_true] at h
  have hh := h a8 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) (h : LK9 a0 a1 a2 a3 a4 a5 a6 a7 a8 = true)
    (a9 : ℕ) (hm : a9 ∈ nb a8) (h0 : a9 ≠ a0) (h1 : a9 ≠ a1) (h2 : a9 ≠ a2) (h3 : a9 ≠ a3) (h4 : a9 ≠ a4) (h5 : a9 ≠ a5) (h6 : a9 ≠ a6) (h7 : a9 ≠ a7) (h8 : a9 ≠ a8) :
    LK10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = true := by
  unfold LK9 at h
  rw [List.all_eq_true] at h
  have hh := h a9 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ) (h : LK10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = true)
    (a10 : ℕ) (hm : a10 ∈ nb a9) (h0 : a10 ≠ a0) (h1 : a10 ≠ a1) (h2 : a10 ≠ a2) (h3 : a10 ≠ a3) (h4 : a10 ≠ a4) (h5 : a10 ≠ a5) (h6 : a10 ≠ a6) (h7 : a10 ≠ a7) (h8 : a10 ≠ a8) (h9 : a10 ≠ a9) :
    LK11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = true := by
  unfold LK10 at h
  rw [List.all_eq_true] at h
  have hh := h a10 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) (h : LK11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = true)
    (a11 : ℕ) (hm : a11 ∈ nb a10) (h0 : a11 ≠ a0) (h1 : a11 ≠ a1) (h2 : a11 ≠ a2) (h3 : a11 ≠ a3) (h4 : a11 ≠ a4) (h5 : a11 ≠ a5) (h6 : a11 ≠ a6) (h7 : a11 ≠ a7) (h8 : a11 ≠ a8) (h9 : a11 ≠ a9) (h10 : a11 ≠ a10) :
    LK12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = true := by
  unfold LK11 at h
  rw [List.all_eq_true] at h
  have hh := h a11 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) (h : LK12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = true)
    (a12 : ℕ) (hm : a12 ∈ nb a11) (h0 : a12 ≠ a0) (h1 : a12 ≠ a1) (h2 : a12 ≠ a2) (h3 : a12 ≠ a3) (h4 : a12 ≠ a4) (h5 : a12 ≠ a5) (h6 : a12 ≠ a6) (h7 : a12 ≠ a7) (h8 : a12 ≠ a8) (h9 : a12 ≠ a9) (h10 : a12 ≠ a10) (h11 : a12 ≠ a11) :
    LK13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = true := by
  unfold LK12 at h
  rw [List.all_eq_true] at h
  have hh := h a12 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) (h : LK13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = true)
    (a13 : ℕ) (hm : a13 ∈ nb a12) (h0 : a13 ≠ a0) (h1 : a13 ≠ a1) (h2 : a13 ≠ a2) (h3 : a13 ≠ a3) (h4 : a13 ≠ a4) (h5 : a13 ≠ a5) (h6 : a13 ≠ a6) (h7 : a13 ≠ a7) (h8 : a13 ≠ a8) (h9 : a13 ≠ a9) (h10 : a13 ≠ a10) (h11 : a13 ≠ a11) (h12 : a13 ≠ a12) :
    LK14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = true := by
  unfold LK13 at h
  rw [List.all_eq_true] at h
  have hh := h a13 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) (h : LK14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = true)
    (a14 : ℕ) (hm : a14 ∈ nb a13) (h0 : a14 ≠ a0) (h1 : a14 ≠ a1) (h2 : a14 ≠ a2) (h3 : a14 ≠ a3) (h4 : a14 ≠ a4) (h5 : a14 ≠ a5) (h6 : a14 ≠ a6) (h7 : a14 ≠ a7) (h8 : a14 ≠ a8) (h9 : a14 ≠ a9) (h10 : a14 ≠ a10) (h11 : a14 ≠ a11) (h12 : a14 ≠ a12) (h13 : a14 ≠ a13) :
    LK15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = true := by
  unfold LK14 at h
  rw [List.all_eq_true] at h
  have hh := h a14 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) (h : LK15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = true)
    (a15 : ℕ) (hm : a15 ∈ nb a14) (h0 : a15 ≠ a0) (h1 : a15 ≠ a1) (h2 : a15 ≠ a2) (h3 : a15 ≠ a3) (h4 : a15 ≠ a4) (h5 : a15 ≠ a5) (h6 : a15 ≠ a6) (h7 : a15 ≠ a7) (h8 : a15 ≠ a8) (h9 : a15 ≠ a9) (h10 : a15 ≠ a10) (h11 : a15 ≠ a11) (h12 : a15 ≠ a12) (h13 : a15 ≠ a13) (h14 : a15 ≠ a14) :
    LK16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 = true := by
  unfold LK15 at h
  rw [List.all_eq_true] at h
  have hh := h a15 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) (h : LK16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 = true)
    (a16 : ℕ) (hm : a16 ∈ nb a15) (h0 : a16 ≠ a0) (h1 : a16 ≠ a1) (h2 : a16 ≠ a2) (h3 : a16 ≠ a3) (h4 : a16 ≠ a4) (h5 : a16 ≠ a5) (h6 : a16 ≠ a6) (h7 : a16 ≠ a7) (h8 : a16 ≠ a8) (h9 : a16 ≠ a9) (h10 : a16 ≠ a10) (h11 : a16 ≠ a11) (h12 : a16 ≠ a12) (h13 : a16 ≠ a13) (h14 : a16 ≠ a14) (h15 : a16 ≠ a15) :
    LK17 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 = true := by
  unfold LK16 at h
  rw [List.all_eq_true] at h
  have hh := h a16 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK17 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : ℕ) (h : LK17 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 = true)
    (a17 : ℕ) (hm : a17 ∈ nb a16) (h0 : a17 ≠ a0) (h1 : a17 ≠ a1) (h2 : a17 ≠ a2) (h3 : a17 ≠ a3) (h4 : a17 ≠ a4) (h5 : a17 ≠ a5) (h6 : a17 ≠ a6) (h7 : a17 ≠ a7) (h8 : a17 ≠ a8) (h9 : a17 ≠ a9) (h10 : a17 ≠ a10) (h11 : a17 ≠ a11) (h12 : a17 ≠ a12) (h13 : a17 ≠ a13) (h14 : a17 ≠ a14) (h15 : a17 ≠ a15) (h16 : a17 ≠ a16) :
    LK18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 = true := by
  unfold LK17 at h
  rw [List.all_eq_true] at h
  have hh := h a17 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK18 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℕ) (h : LK18 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 = true)
    (a18 : ℕ) (hm : a18 ∈ nb a17) (h0 : a18 ≠ a0) (h1 : a18 ≠ a1) (h2 : a18 ≠ a2) (h3 : a18 ≠ a3) (h4 : a18 ≠ a4) (h5 : a18 ≠ a5) (h6 : a18 ≠ a6) (h7 : a18 ≠ a7) (h8 : a18 ≠ a8) (h9 : a18 ≠ a9) (h10 : a18 ≠ a10) (h11 : a18 ≠ a11) (h12 : a18 ≠ a12) (h13 : a18 ≠ a13) (h14 : a18 ≠ a14) (h15 : a18 ≠ a15) (h16 : a18 ≠ a16) (h17 : a18 ≠ a17) :
    LK19 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 = true := by
  unfold LK18 at h
  rw [List.all_eq_true] at h
  have hh := h a18 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK19 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ) (h : LK19 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 = true)
    (a19 : ℕ) (hm : a19 ∈ nb a18) (h0 : a19 ≠ a0) (h1 : a19 ≠ a1) (h2 : a19 ≠ a2) (h3 : a19 ≠ a3) (h4 : a19 ≠ a4) (h5 : a19 ≠ a5) (h6 : a19 ≠ a6) (h7 : a19 ≠ a7) (h8 : a19 ≠ a8) (h9 : a19 ≠ a9) (h10 : a19 ≠ a10) (h11 : a19 ≠ a11) (h12 : a19 ≠ a12) (h13 : a19 ≠ a13) (h14 : a19 ≠ a14) (h15 : a19 ≠ a15) (h16 : a19 ≠ a16) (h17 : a19 ≠ a17) (h18 : a19 ≠ a18) :
    LK20 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 = true := by
  unfold LK19 at h
  rw [List.all_eq_true] at h
  have hh := h a19 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK20 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : ℕ) (h : LK20 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 = true)
    (a20 : ℕ) (hm : a20 ∈ nb a19) (h0 : a20 ≠ a0) (h1 : a20 ≠ a1) (h2 : a20 ≠ a2) (h3 : a20 ≠ a3) (h4 : a20 ≠ a4) (h5 : a20 ≠ a5) (h6 : a20 ≠ a6) (h7 : a20 ≠ a7) (h8 : a20 ≠ a8) (h9 : a20 ≠ a9) (h10 : a20 ≠ a10) (h11 : a20 ≠ a11) (h12 : a20 ≠ a12) (h13 : a20 ≠ a13) (h14 : a20 ≠ a14) (h15 : a20 ≠ a15) (h16 : a20 ≠ a16) (h17 : a20 ≠ a17) (h18 : a20 ≠ a18) (h19 : a20 ≠ a19) :
    LK21 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = true := by
  unfold LK20 at h
  rw [List.all_eq_true] at h
  have hh := h a20 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK21 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℕ) (h : LK21 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 = true)
    (a21 : ℕ) (hm : a21 ∈ nb a20) (h0 : a21 ≠ a0) (h1 : a21 ≠ a1) (h2 : a21 ≠ a2) (h3 : a21 ≠ a3) (h4 : a21 ≠ a4) (h5 : a21 ≠ a5) (h6 : a21 ≠ a6) (h7 : a21 ≠ a7) (h8 : a21 ≠ a8) (h9 : a21 ≠ a9) (h10 : a21 ≠ a10) (h11 : a21 ≠ a11) (h12 : a21 ≠ a12) (h13 : a21 ≠ a13) (h14 : a21 ≠ a14) (h15 : a21 ≠ a15) (h16 : a21 ≠ a16) (h17 : a21 ≠ a17) (h18 : a21 ≠ a18) (h19 : a21 ≠ a19) (h20 : a21 ≠ a20) :
    LK22 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 = true := by
  unfold LK21 at h
  rw [List.all_eq_true] at h
  have hh := h a21 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK22 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : ℕ) (h : LK22 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 = true)
    (a22 : ℕ) (hm : a22 ∈ nb a21) (h0 : a22 ≠ a0) (h1 : a22 ≠ a1) (h2 : a22 ≠ a2) (h3 : a22 ≠ a3) (h4 : a22 ≠ a4) (h5 : a22 ≠ a5) (h6 : a22 ≠ a6) (h7 : a22 ≠ a7) (h8 : a22 ≠ a8) (h9 : a22 ≠ a9) (h10 : a22 ≠ a10) (h11 : a22 ≠ a11) (h12 : a22 ≠ a12) (h13 : a22 ≠ a13) (h14 : a22 ≠ a14) (h15 : a22 ≠ a15) (h16 : a22 ≠ a16) (h17 : a22 ≠ a17) (h18 : a22 ≠ a18) (h19 : a22 ≠ a19) (h20 : a22 ≠ a20) (h21 : a22 ≠ a21) :
    LK23 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 = true := by
  unfold LK22 at h
  rw [List.all_eq_true] at h
  have hh := h a22 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK23 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℕ) (h : LK23 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 = true)
    (a23 : ℕ) (hm : a23 ∈ nb a22) (h0 : a23 ≠ a0) (h1 : a23 ≠ a1) (h2 : a23 ≠ a2) (h3 : a23 ≠ a3) (h4 : a23 ≠ a4) (h5 : a23 ≠ a5) (h6 : a23 ≠ a6) (h7 : a23 ≠ a7) (h8 : a23 ≠ a8) (h9 : a23 ≠ a9) (h10 : a23 ≠ a10) (h11 : a23 ≠ a11) (h12 : a23 ≠ a12) (h13 : a23 ≠ a13) (h14 : a23 ≠ a14) (h15 : a23 ≠ a15) (h16 : a23 ≠ a16) (h17 : a23 ≠ a17) (h18 : a23 ≠ a18) (h19 : a23 ≠ a19) (h20 : a23 ≠ a20) (h21 : a23 ≠ a21) (h22 : a23 ≠ a22) :
    LK24 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 = true := by
  unfold LK23 at h
  rw [List.all_eq_true] at h
  have hh := h a23 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK24 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℕ) (h : LK24 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 = true)
    (a24 : ℕ) (hm : a24 ∈ nb a23) (h0 : a24 ≠ a0) (h1 : a24 ≠ a1) (h2 : a24 ≠ a2) (h3 : a24 ≠ a3) (h4 : a24 ≠ a4) (h5 : a24 ≠ a5) (h6 : a24 ≠ a6) (h7 : a24 ≠ a7) (h8 : a24 ≠ a8) (h9 : a24 ≠ a9) (h10 : a24 ≠ a10) (h11 : a24 ≠ a11) (h12 : a24 ≠ a12) (h13 : a24 ≠ a13) (h14 : a24 ≠ a14) (h15 : a24 ≠ a15) (h16 : a24 ≠ a16) (h17 : a24 ≠ a17) (h18 : a24 ≠ a18) (h19 : a24 ≠ a19) (h20 : a24 ≠ a20) (h21 : a24 ≠ a21) (h22 : a24 ≠ a22) (h23 : a24 ≠ a23) :
    LK25 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 = true := by
  unfold LK24 at h
  rw [List.all_eq_true] at h
  have hh := h a24 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK25 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : ℕ) (h : LK25 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 = true)
    (a25 : ℕ) (hm : a25 ∈ nb a24) (h0 : a25 ≠ a0) (h1 : a25 ≠ a1) (h2 : a25 ≠ a2) (h3 : a25 ≠ a3) (h4 : a25 ≠ a4) (h5 : a25 ≠ a5) (h6 : a25 ≠ a6) (h7 : a25 ≠ a7) (h8 : a25 ≠ a8) (h9 : a25 ≠ a9) (h10 : a25 ≠ a10) (h11 : a25 ≠ a11) (h12 : a25 ≠ a12) (h13 : a25 ≠ a13) (h14 : a25 ≠ a14) (h15 : a25 ≠ a15) (h16 : a25 ≠ a16) (h17 : a25 ≠ a17) (h18 : a25 ≠ a18) (h19 : a25 ≠ a19) (h20 : a25 ≠ a20) (h21 : a25 ≠ a21) (h22 : a25 ≠ a22) (h23 : a25 ≠ a23) (h24 : a25 ≠ a24) :
    LK26 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 = true := by
  unfold LK25 at h
  rw [List.all_eq_true] at h
  have hh := h a25 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK26 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 : ℕ) (h : LK26 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 = true)
    (a26 : ℕ) (hm : a26 ∈ nb a25) (h0 : a26 ≠ a0) (h1 : a26 ≠ a1) (h2 : a26 ≠ a2) (h3 : a26 ≠ a3) (h4 : a26 ≠ a4) (h5 : a26 ≠ a5) (h6 : a26 ≠ a6) (h7 : a26 ≠ a7) (h8 : a26 ≠ a8) (h9 : a26 ≠ a9) (h10 : a26 ≠ a10) (h11 : a26 ≠ a11) (h12 : a26 ≠ a12) (h13 : a26 ≠ a13) (h14 : a26 ≠ a14) (h15 : a26 ≠ a15) (h16 : a26 ≠ a16) (h17 : a26 ≠ a17) (h18 : a26 ≠ a18) (h19 : a26 ≠ a19) (h20 : a26 ≠ a20) (h21 : a26 ≠ a21) (h22 : a26 ≠ a22) (h23 : a26 ≠ a23) (h24 : a26 ≠ a24) (h25 : a26 ≠ a25) :
    LK27 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 = true := by
  unfold LK26 at h
  rw [List.all_eq_true] at h
  have hh := h a26 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK27 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℕ) (h : LK27 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 = true)
    (a27 : ℕ) (hm : a27 ∈ nb a26) (h0 : a27 ≠ a0) (h1 : a27 ≠ a1) (h2 : a27 ≠ a2) (h3 : a27 ≠ a3) (h4 : a27 ≠ a4) (h5 : a27 ≠ a5) (h6 : a27 ≠ a6) (h7 : a27 ≠ a7) (h8 : a27 ≠ a8) (h9 : a27 ≠ a9) (h10 : a27 ≠ a10) (h11 : a27 ≠ a11) (h12 : a27 ≠ a12) (h13 : a27 ≠ a13) (h14 : a27 ≠ a14) (h15 : a27 ≠ a15) (h16 : a27 ≠ a16) (h17 : a27 ≠ a17) (h18 : a27 ≠ a18) (h19 : a27 ≠ a19) (h20 : a27 ≠ a20) (h21 : a27 ≠ a21) (h22 : a27 ≠ a22) (h23 : a27 ≠ a23) (h24 : a27 ≠ a24) (h25 : a27 ≠ a25) (h26 : a27 ≠ a26) :
    LK28 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 = true := by
  unfold LK27 at h
  rw [List.all_eq_true] at h
  have hh := h a27 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK28 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 : ℕ) (h : LK28 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 = true)
    (a28 : ℕ) (hm : a28 ∈ nb a27) (h0 : a28 ≠ a0) (h1 : a28 ≠ a1) (h2 : a28 ≠ a2) (h3 : a28 ≠ a3) (h4 : a28 ≠ a4) (h5 : a28 ≠ a5) (h6 : a28 ≠ a6) (h7 : a28 ≠ a7) (h8 : a28 ≠ a8) (h9 : a28 ≠ a9) (h10 : a28 ≠ a10) (h11 : a28 ≠ a11) (h12 : a28 ≠ a12) (h13 : a28 ≠ a13) (h14 : a28 ≠ a14) (h15 : a28 ≠ a15) (h16 : a28 ≠ a16) (h17 : a28 ≠ a17) (h18 : a28 ≠ a18) (h19 : a28 ≠ a19) (h20 : a28 ≠ a20) (h21 : a28 ≠ a21) (h22 : a28 ≠ a22) (h23 : a28 ≠ a23) (h24 : a28 ≠ a24) (h25 : a28 ≠ a25) (h26 : a28 ≠ a26) (h27 : a28 ≠ a27) :
    LK29 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 = true := by
  unfold LK28 at h
  rw [List.all_eq_true] at h
  have hh := h a28 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK29 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 : ℕ) (h : LK29 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 = true)
    (a29 : ℕ) (hm : a29 ∈ nb a28) (h0 : a29 ≠ a0) (h1 : a29 ≠ a1) (h2 : a29 ≠ a2) (h3 : a29 ≠ a3) (h4 : a29 ≠ a4) (h5 : a29 ≠ a5) (h6 : a29 ≠ a6) (h7 : a29 ≠ a7) (h8 : a29 ≠ a8) (h9 : a29 ≠ a9) (h10 : a29 ≠ a10) (h11 : a29 ≠ a11) (h12 : a29 ≠ a12) (h13 : a29 ≠ a13) (h14 : a29 ≠ a14) (h15 : a29 ≠ a15) (h16 : a29 ≠ a16) (h17 : a29 ≠ a17) (h18 : a29 ≠ a18) (h19 : a29 ≠ a19) (h20 : a29 ≠ a20) (h21 : a29 ≠ a21) (h22 : a29 ≠ a22) (h23 : a29 ≠ a23) (h24 : a29 ≠ a24) (h25 : a29 ≠ a25) (h26 : a29 ≠ a26) (h27 : a29 ≠ a27) (h28 : a29 ≠ a28) :
    LK30 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 = true := by
  unfold LK29 at h
  rw [List.all_eq_true] at h
  have hh := h a29 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK30 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : ℕ) (h : LK30 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 = true)
    (a30 : ℕ) (hm : a30 ∈ nb a29) (h0 : a30 ≠ a0) (h1 : a30 ≠ a1) (h2 : a30 ≠ a2) (h3 : a30 ≠ a3) (h4 : a30 ≠ a4) (h5 : a30 ≠ a5) (h6 : a30 ≠ a6) (h7 : a30 ≠ a7) (h8 : a30 ≠ a8) (h9 : a30 ≠ a9) (h10 : a30 ≠ a10) (h11 : a30 ≠ a11) (h12 : a30 ≠ a12) (h13 : a30 ≠ a13) (h14 : a30 ≠ a14) (h15 : a30 ≠ a15) (h16 : a30 ≠ a16) (h17 : a30 ≠ a17) (h18 : a30 ≠ a18) (h19 : a30 ≠ a19) (h20 : a30 ≠ a20) (h21 : a30 ≠ a21) (h22 : a30 ≠ a22) (h23 : a30 ≠ a23) (h24 : a30 ≠ a24) (h25 : a30 ≠ a25) (h26 : a30 ≠ a26) (h27 : a30 ≠ a27) (h28 : a30 ≠ a28) (h29 : a30 ≠ a29) :
    LK31 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 = true := by
  unfold LK30 at h
  rw [List.all_eq_true] at h
  have hh := h a30 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  exact hh

lemma SK31 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 : ℕ) (h : LK31 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 = true)
    (a31 : ℕ) (hm : a31 ∈ nb a30) (h0 : a31 ≠ a0) (h1 : a31 ≠ a1) (h2 : a31 ≠ a2) (h3 : a31 ≠ a3) (h4 : a31 ≠ a4) (h5 : a31 ≠ a5) (h6 : a31 ≠ a6) (h7 : a31 ≠ a7) (h8 : a31 ≠ a8) (h9 : a31 ≠ a9) (h10 : a31 ≠ a10) (h11 : a31 ≠ a11) (h12 : a31 ≠ a12) (h13 : a31 ≠ a13) (h14 : a31 ≠ a14) (h15 : a31 ≠ a15) (h16 : a31 ≠ a16) (h17 : a31 ≠ a17) (h18 : a31 ≠ a18) (h19 : a31 ≠ a19) (h20 : a31 ≠ a20) (h21 : a31 ≠ a21) (h22 : a31 ≠ a22) (h23 : a31 ≠ a23) (h24 : a31 ≠ a24) (h25 : a31 ≠ a25) (h26 : a31 ≠ a26) (h27 : a31 ≠ a27) (h28 : a31 ≠ a28) (h29 : a31 ≠ a29) (h30 : a31 ≠ a30) :
    IsSquare (a31 + a0) → (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] : Fin 32 → ℕ) = Bv ∨ (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] : Fin 32 → ℕ) = Bv2 := by
  unfold LK31 at h
  rw [List.all_eq_true] at h
  have hh := h a31 hm
  simp only [q, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hh
  intro hl
  simp only [q, hl, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hh
  exact hh

lemma classify (c : Fin 32 → ℕ) (hc : IsSquareCircle 32 c) :
    ∃ k : Fin 32, (∀ i, c i = Bv (i + k)) ∨ (∀ i, c i = Bv (k - i)) := by
  obtain ⟨hinj, hrange, hsq⟩ := hc
  have hsub : Finset.univ.image c ⊆ Finset.Icc 1 32 := by
    intro x hx
    simp only [q, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [Finset.mem_Icc, hrange i]
  have hcard : (Finset.univ.image c).card = 32 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have h32 : (32 : ℕ) ∈ Finset.univ.image c := by rw [heq]; simp
  simp only [q, Finset.mem_image, Finset.mem_univ, true_and] at h32
  obtain ⟨j, hj⟩ := h32
  have hrot : ∀ i : Fin 32, finRotate 32 i = i + 1 := fun i => finRotate_apply i
  set a : Fin 32 → ℕ := fun k => c (j + k) with ha_def
  have ha : ∀ k : Fin 32, IsSquare (a k + a (k + 1)) := by
    intro k
    have := hsq (j + k)
    rw [hrot, add_assoc] at this
    exact this
  have hA : ∀ p q : Fin 32, p ≠ q → a p ≠ a q :=
    fun p q hpq h => hpq (add_left_cancel (hinj h))
  have hsucc : ∀ k : Fin 32, k + 1 ≠ k := by decide
  have hm : ∀ k : Fin 32, a (k + 1) ∈ nb (a k) := by
    intro k
    apply mem
    · exact (hrange _).2
    · exact (hrange _).1
    · exact (hrange _).2
    · exact fun h => hA k (k + 1) (hsucc k).symm h
    · exact ha k
  have h00 : a 0 = 32 := by simp [a, hj]
  have hfun : a = ![a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14, a 15, a 16, a 17, a 18, a 19, a 20, a 21, a 22, a 23, a 24, a 25, a 26, a 27, a 28, a 29, a 30, a 31] := by
    funext k
    fin_cases k <;> rfl
  have t1 : LK1 (a 0) = true := by rw [h00]; exact top
  have t2 := SK1 (a 0) t1 (a 1) (hm 0) (hA 1 0 (by decide))
  have t3 := SK2 (a 0) (a 1) t2 (a 2) (hm 1) (hA 2 0 (by decide)) (hA 2 1 (by decide))
  have t4 := SK3 (a 0) (a 1) (a 2) t3 (a 3) (hm 2) (hA 3 0 (by decide)) (hA 3 1 (by decide)) (hA 3 2 (by decide))
  have t5 := SK4 (a 0) (a 1) (a 2) (a 3) t4 (a 4) (hm 3) (hA 4 0 (by decide)) (hA 4 1 (by decide)) (hA 4 2 (by decide)) (hA 4 3 (by decide))
  have t6 := SK5 (a 0) (a 1) (a 2) (a 3) (a 4) t5 (a 5) (hm 4) (hA 5 0 (by decide)) (hA 5 1 (by decide)) (hA 5 2 (by decide)) (hA 5 3 (by decide)) (hA 5 4 (by decide))
  have t7 := SK6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) t6 (a 6) (hm 5) (hA 6 0 (by decide)) (hA 6 1 (by decide)) (hA 6 2 (by decide)) (hA 6 3 (by decide)) (hA 6 4 (by decide)) (hA 6 5 (by decide))
  have t8 := SK7 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) t7 (a 7) (hm 6) (hA 7 0 (by decide)) (hA 7 1 (by decide)) (hA 7 2 (by decide)) (hA 7 3 (by decide)) (hA 7 4 (by decide)) (hA 7 5 (by decide)) (hA 7 6 (by decide))
  have t9 := SK8 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) t8 (a 8) (hm 7) (hA 8 0 (by decide)) (hA 8 1 (by decide)) (hA 8 2 (by decide)) (hA 8 3 (by decide)) (hA 8 4 (by decide)) (hA 8 5 (by decide)) (hA 8 6 (by decide)) (hA 8 7 (by decide))
  have t10 := SK9 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) t9 (a 9) (hm 8) (hA 9 0 (by decide)) (hA 9 1 (by decide)) (hA 9 2 (by decide)) (hA 9 3 (by decide)) (hA 9 4 (by decide)) (hA 9 5 (by decide)) (hA 9 6 (by decide)) (hA 9 7 (by decide)) (hA 9 8 (by decide))
  have t11 := SK10 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) t10 (a 10) (hm 9) (hA 10 0 (by decide)) (hA 10 1 (by decide)) (hA 10 2 (by decide)) (hA 10 3 (by decide)) (hA 10 4 (by decide)) (hA 10 5 (by decide)) (hA 10 6 (by decide)) (hA 10 7 (by decide)) (hA 10 8 (by decide)) (hA 10 9 (by decide))
  have t12 := SK11 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) t11 (a 11) (hm 10) (hA 11 0 (by decide)) (hA 11 1 (by decide)) (hA 11 2 (by decide)) (hA 11 3 (by decide)) (hA 11 4 (by decide)) (hA 11 5 (by decide)) (hA 11 6 (by decide)) (hA 11 7 (by decide)) (hA 11 8 (by decide)) (hA 11 9 (by decide)) (hA 11 10 (by decide))
  have t13 := SK12 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) t12 (a 12) (hm 11) (hA 12 0 (by decide)) (hA 12 1 (by decide)) (hA 12 2 (by decide)) (hA 12 3 (by decide)) (hA 12 4 (by decide)) (hA 12 5 (by decide)) (hA 12 6 (by decide)) (hA 12 7 (by decide)) (hA 12 8 (by decide)) (hA 12 9 (by decide)) (hA 12 10 (by decide)) (hA 12 11 (by decide))
  have t14 := SK13 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) t13 (a 13) (hm 12) (hA 13 0 (by decide)) (hA 13 1 (by decide)) (hA 13 2 (by decide)) (hA 13 3 (by decide)) (hA 13 4 (by decide)) (hA 13 5 (by decide)) (hA 13 6 (by decide)) (hA 13 7 (by decide)) (hA 13 8 (by decide)) (hA 13 9 (by decide)) (hA 13 10 (by decide)) (hA 13 11 (by decide)) (hA 13 12 (by decide))
  have t15 := SK14 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) t14 (a 14) (hm 13) (hA 14 0 (by decide)) (hA 14 1 (by decide)) (hA 14 2 (by decide)) (hA 14 3 (by decide)) (hA 14 4 (by decide)) (hA 14 5 (by decide)) (hA 14 6 (by decide)) (hA 14 7 (by decide)) (hA 14 8 (by decide)) (hA 14 9 (by decide)) (hA 14 10 (by decide)) (hA 14 11 (by decide)) (hA 14 12 (by decide)) (hA 14 13 (by decide))
  have t16 := SK15 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) t15 (a 15) (hm 14) (hA 15 0 (by decide)) (hA 15 1 (by decide)) (hA 15 2 (by decide)) (hA 15 3 (by decide)) (hA 15 4 (by decide)) (hA 15 5 (by decide)) (hA 15 6 (by decide)) (hA 15 7 (by decide)) (hA 15 8 (by decide)) (hA 15 9 (by decide)) (hA 15 10 (by decide)) (hA 15 11 (by decide)) (hA 15 12 (by decide)) (hA 15 13 (by decide)) (hA 15 14 (by decide))
  have t17 := SK16 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) t16 (a 16) (hm 15) (hA 16 0 (by decide)) (hA 16 1 (by decide)) (hA 16 2 (by decide)) (hA 16 3 (by decide)) (hA 16 4 (by decide)) (hA 16 5 (by decide)) (hA 16 6 (by decide)) (hA 16 7 (by decide)) (hA 16 8 (by decide)) (hA 16 9 (by decide)) (hA 16 10 (by decide)) (hA 16 11 (by decide)) (hA 16 12 (by decide)) (hA 16 13 (by decide)) (hA 16 14 (by decide)) (hA 16 15 (by decide))
  have t18 := SK17 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) t17 (a 17) (hm 16) (hA 17 0 (by decide)) (hA 17 1 (by decide)) (hA 17 2 (by decide)) (hA 17 3 (by decide)) (hA 17 4 (by decide)) (hA 17 5 (by decide)) (hA 17 6 (by decide)) (hA 17 7 (by decide)) (hA 17 8 (by decide)) (hA 17 9 (by decide)) (hA 17 10 (by decide)) (hA 17 11 (by decide)) (hA 17 12 (by decide)) (hA 17 13 (by decide)) (hA 17 14 (by decide)) (hA 17 15 (by decide)) (hA 17 16 (by decide))
  have t19 := SK18 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) t18 (a 18) (hm 17) (hA 18 0 (by decide)) (hA 18 1 (by decide)) (hA 18 2 (by decide)) (hA 18 3 (by decide)) (hA 18 4 (by decide)) (hA 18 5 (by decide)) (hA 18 6 (by decide)) (hA 18 7 (by decide)) (hA 18 8 (by decide)) (hA 18 9 (by decide)) (hA 18 10 (by decide)) (hA 18 11 (by decide)) (hA 18 12 (by decide)) (hA 18 13 (by decide)) (hA 18 14 (by decide)) (hA 18 15 (by decide)) (hA 18 16 (by decide)) (hA 18 17 (by decide))
  have t20 := SK19 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) t19 (a 19) (hm 18) (hA 19 0 (by decide)) (hA 19 1 (by decide)) (hA 19 2 (by decide)) (hA 19 3 (by decide)) (hA 19 4 (by decide)) (hA 19 5 (by decide)) (hA 19 6 (by decide)) (hA 19 7 (by decide)) (hA 19 8 (by decide)) (hA 19 9 (by decide)) (hA 19 10 (by decide)) (hA 19 11 (by decide)) (hA 19 12 (by decide)) (hA 19 13 (by decide)) (hA 19 14 (by decide)) (hA 19 15 (by decide)) (hA 19 16 (by decide)) (hA 19 17 (by decide)) (hA 19 18 (by decide))
  have t21 := SK20 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) t20 (a 20) (hm 19) (hA 20 0 (by decide)) (hA 20 1 (by decide)) (hA 20 2 (by decide)) (hA 20 3 (by decide)) (hA 20 4 (by decide)) (hA 20 5 (by decide)) (hA 20 6 (by decide)) (hA 20 7 (by decide)) (hA 20 8 (by decide)) (hA 20 9 (by decide)) (hA 20 10 (by decide)) (hA 20 11 (by decide)) (hA 20 12 (by decide)) (hA 20 13 (by decide)) (hA 20 14 (by decide)) (hA 20 15 (by decide)) (hA 20 16 (by decide)) (hA 20 17 (by decide)) (hA 20 18 (by decide)) (hA 20 19 (by decide))
  have t22 := SK21 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) t21 (a 21) (hm 20) (hA 21 0 (by decide)) (hA 21 1 (by decide)) (hA 21 2 (by decide)) (hA 21 3 (by decide)) (hA 21 4 (by decide)) (hA 21 5 (by decide)) (hA 21 6 (by decide)) (hA 21 7 (by decide)) (hA 21 8 (by decide)) (hA 21 9 (by decide)) (hA 21 10 (by decide)) (hA 21 11 (by decide)) (hA 21 12 (by decide)) (hA 21 13 (by decide)) (hA 21 14 (by decide)) (hA 21 15 (by decide)) (hA 21 16 (by decide)) (hA 21 17 (by decide)) (hA 21 18 (by decide)) (hA 21 19 (by decide)) (hA 21 20 (by decide))
  have t23 := SK22 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) t22 (a 22) (hm 21) (hA 22 0 (by decide)) (hA 22 1 (by decide)) (hA 22 2 (by decide)) (hA 22 3 (by decide)) (hA 22 4 (by decide)) (hA 22 5 (by decide)) (hA 22 6 (by decide)) (hA 22 7 (by decide)) (hA 22 8 (by decide)) (hA 22 9 (by decide)) (hA 22 10 (by decide)) (hA 22 11 (by decide)) (hA 22 12 (by decide)) (hA 22 13 (by decide)) (hA 22 14 (by decide)) (hA 22 15 (by decide)) (hA 22 16 (by decide)) (hA 22 17 (by decide)) (hA 22 18 (by decide)) (hA 22 19 (by decide)) (hA 22 20 (by decide)) (hA 22 21 (by decide))
  have t24 := SK23 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) t23 (a 23) (hm 22) (hA 23 0 (by decide)) (hA 23 1 (by decide)) (hA 23 2 (by decide)) (hA 23 3 (by decide)) (hA 23 4 (by decide)) (hA 23 5 (by decide)) (hA 23 6 (by decide)) (hA 23 7 (by decide)) (hA 23 8 (by decide)) (hA 23 9 (by decide)) (hA 23 10 (by decide)) (hA 23 11 (by decide)) (hA 23 12 (by decide)) (hA 23 13 (by decide)) (hA 23 14 (by decide)) (hA 23 15 (by decide)) (hA 23 16 (by decide)) (hA 23 17 (by decide)) (hA 23 18 (by decide)) (hA 23 19 (by decide)) (hA 23 20 (by decide)) (hA 23 21 (by decide)) (hA 23 22 (by decide))
  have t25 := SK24 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) t24 (a 24) (hm 23) (hA 24 0 (by decide)) (hA 24 1 (by decide)) (hA 24 2 (by decide)) (hA 24 3 (by decide)) (hA 24 4 (by decide)) (hA 24 5 (by decide)) (hA 24 6 (by decide)) (hA 24 7 (by decide)) (hA 24 8 (by decide)) (hA 24 9 (by decide)) (hA 24 10 (by decide)) (hA 24 11 (by decide)) (hA 24 12 (by decide)) (hA 24 13 (by decide)) (hA 24 14 (by decide)) (hA 24 15 (by decide)) (hA 24 16 (by decide)) (hA 24 17 (by decide)) (hA 24 18 (by decide)) (hA 24 19 (by decide)) (hA 24 20 (by decide)) (hA 24 21 (by decide)) (hA 24 22 (by decide)) (hA 24 23 (by decide))
  have t26 := SK25 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) t25 (a 25) (hm 24) (hA 25 0 (by decide)) (hA 25 1 (by decide)) (hA 25 2 (by decide)) (hA 25 3 (by decide)) (hA 25 4 (by decide)) (hA 25 5 (by decide)) (hA 25 6 (by decide)) (hA 25 7 (by decide)) (hA 25 8 (by decide)) (hA 25 9 (by decide)) (hA 25 10 (by decide)) (hA 25 11 (by decide)) (hA 25 12 (by decide)) (hA 25 13 (by decide)) (hA 25 14 (by decide)) (hA 25 15 (by decide)) (hA 25 16 (by decide)) (hA 25 17 (by decide)) (hA 25 18 (by decide)) (hA 25 19 (by decide)) (hA 25 20 (by decide)) (hA 25 21 (by decide)) (hA 25 22 (by decide)) (hA 25 23 (by decide)) (hA 25 24 (by decide))
  have t27 := SK26 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) t26 (a 26) (hm 25) (hA 26 0 (by decide)) (hA 26 1 (by decide)) (hA 26 2 (by decide)) (hA 26 3 (by decide)) (hA 26 4 (by decide)) (hA 26 5 (by decide)) (hA 26 6 (by decide)) (hA 26 7 (by decide)) (hA 26 8 (by decide)) (hA 26 9 (by decide)) (hA 26 10 (by decide)) (hA 26 11 (by decide)) (hA 26 12 (by decide)) (hA 26 13 (by decide)) (hA 26 14 (by decide)) (hA 26 15 (by decide)) (hA 26 16 (by decide)) (hA 26 17 (by decide)) (hA 26 18 (by decide)) (hA 26 19 (by decide)) (hA 26 20 (by decide)) (hA 26 21 (by decide)) (hA 26 22 (by decide)) (hA 26 23 (by decide)) (hA 26 24 (by decide)) (hA 26 25 (by decide))
  have t28 := SK27 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) t27 (a 27) (hm 26) (hA 27 0 (by decide)) (hA 27 1 (by decide)) (hA 27 2 (by decide)) (hA 27 3 (by decide)) (hA 27 4 (by decide)) (hA 27 5 (by decide)) (hA 27 6 (by decide)) (hA 27 7 (by decide)) (hA 27 8 (by decide)) (hA 27 9 (by decide)) (hA 27 10 (by decide)) (hA 27 11 (by decide)) (hA 27 12 (by decide)) (hA 27 13 (by decide)) (hA 27 14 (by decide)) (hA 27 15 (by decide)) (hA 27 16 (by decide)) (hA 27 17 (by decide)) (hA 27 18 (by decide)) (hA 27 19 (by decide)) (hA 27 20 (by decide)) (hA 27 21 (by decide)) (hA 27 22 (by decide)) (hA 27 23 (by decide)) (hA 27 24 (by decide)) (hA 27 25 (by decide)) (hA 27 26 (by decide))
  have t29 := SK28 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) (a 27) t28 (a 28) (hm 27) (hA 28 0 (by decide)) (hA 28 1 (by decide)) (hA 28 2 (by decide)) (hA 28 3 (by decide)) (hA 28 4 (by decide)) (hA 28 5 (by decide)) (hA 28 6 (by decide)) (hA 28 7 (by decide)) (hA 28 8 (by decide)) (hA 28 9 (by decide)) (hA 28 10 (by decide)) (hA 28 11 (by decide)) (hA 28 12 (by decide)) (hA 28 13 (by decide)) (hA 28 14 (by decide)) (hA 28 15 (by decide)) (hA 28 16 (by decide)) (hA 28 17 (by decide)) (hA 28 18 (by decide)) (hA 28 19 (by decide)) (hA 28 20 (by decide)) (hA 28 21 (by decide)) (hA 28 22 (by decide)) (hA 28 23 (by decide)) (hA 28 24 (by decide)) (hA 28 25 (by decide)) (hA 28 26 (by decide)) (hA 28 27 (by decide))
  have t30 := SK29 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) (a 27) (a 28) t29 (a 29) (hm 28) (hA 29 0 (by decide)) (hA 29 1 (by decide)) (hA 29 2 (by decide)) (hA 29 3 (by decide)) (hA 29 4 (by decide)) (hA 29 5 (by decide)) (hA 29 6 (by decide)) (hA 29 7 (by decide)) (hA 29 8 (by decide)) (hA 29 9 (by decide)) (hA 29 10 (by decide)) (hA 29 11 (by decide)) (hA 29 12 (by decide)) (hA 29 13 (by decide)) (hA 29 14 (by decide)) (hA 29 15 (by decide)) (hA 29 16 (by decide)) (hA 29 17 (by decide)) (hA 29 18 (by decide)) (hA 29 19 (by decide)) (hA 29 20 (by decide)) (hA 29 21 (by decide)) (hA 29 22 (by decide)) (hA 29 23 (by decide)) (hA 29 24 (by decide)) (hA 29 25 (by decide)) (hA 29 26 (by decide)) (hA 29 27 (by decide)) (hA 29 28 (by decide))
  have t31 := SK30 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) (a 27) (a 28) (a 29) t30 (a 30) (hm 29) (hA 30 0 (by decide)) (hA 30 1 (by decide)) (hA 30 2 (by decide)) (hA 30 3 (by decide)) (hA 30 4 (by decide)) (hA 30 5 (by decide)) (hA 30 6 (by decide)) (hA 30 7 (by decide)) (hA 30 8 (by decide)) (hA 30 9 (by decide)) (hA 30 10 (by decide)) (hA 30 11 (by decide)) (hA 30 12 (by decide)) (hA 30 13 (by decide)) (hA 30 14 (by decide)) (hA 30 15 (by decide)) (hA 30 16 (by decide)) (hA 30 17 (by decide)) (hA 30 18 (by decide)) (hA 30 19 (by decide)) (hA 30 20 (by decide)) (hA 30 21 (by decide)) (hA 30 22 (by decide)) (hA 30 23 (by decide)) (hA 30 24 (by decide)) (hA 30 25 (by decide)) (hA 30 26 (by decide)) (hA 30 27 (by decide)) (hA 30 28 (by decide)) (hA 30 29 (by decide))
  have key := SK31 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23) (a 24) (a 25) (a 26) (a 27) (a 28) (a 29) (a 30) t31 (a 31) (hm 30) (hA 31 0 (by decide)) (hA 31 1 (by decide)) (hA 31 2 (by decide)) (hA 31 3 (by decide)) (hA 31 4 (by decide)) (hA 31 5 (by decide)) (hA 31 6 (by decide)) (hA 31 7 (by decide)) (hA 31 8 (by decide)) (hA 31 9 (by decide)) (hA 31 10 (by decide)) (hA 31 11 (by decide)) (hA 31 12 (by decide)) (hA 31 13 (by decide)) (hA 31 14 (by decide)) (hA 31 15 (by decide)) (hA 31 16 (by decide)) (hA 31 17 (by decide)) (hA 31 18 (by decide)) (hA 31 19 (by decide)) (hA 31 20 (by decide)) (hA 31 21 (by decide)) (hA 31 22 (by decide)) (hA 31 23 (by decide)) (hA 31 24 (by decide)) (hA 31 25 (by decide)) (hA 31 26 (by decide)) (hA 31 27 (by decide)) (hA 31 28 (by decide)) (hA 31 29 (by decide)) (hA 31 30 (by decide)) (ha 31)
  rw [← hfun] at key
  rcases key with hk | hk
  · refine ⟨-j, Or.inl fun i => ?_⟩
    have := congrFun hk (i - j)
    simp only [q, a, add_sub_cancel] at this
    rw [this, sub_eq_add_neg]
  · refine ⟨j, Or.inr fun i => ?_⟩
    have := congrFun hk (i - j)
    simp only [q, a, add_sub_cancel] at this
    rw [this, hB2, neg_sub]

theorem OMA.solution : type_of% @OMA.S_mo_408235.main := by
  intro c d hc hd
  obtain ⟨k1, hc1 | hc1⟩ := classify c hc <;>
    obtain ⟨k2, hd2 | hd2⟩ := classify d hd
  · have e : ∀ y, Bv y = c (y - k1) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k2 - k1, Or.inl fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, Bv y = c (y - k1) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k2 - k1, Or.inr fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, Bv y = c (k1 - y) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k1 - k2, Or.inr fun i => by rw [hd2, e]; congr 1; abel⟩
  · have e : ∀ y, Bv y = c (k1 - y) := fun y => by rw [hc1]; congr 1; abel
    exact ⟨k1 - k2, Or.inl fun i => by rw [hd2, e]; congr 1; abel⟩
