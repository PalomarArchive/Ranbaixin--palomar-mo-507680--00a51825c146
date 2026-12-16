module

public import Mathlib

/-!
# A weighted bound for the number of generalized Pell chains

This formalizes and sharpens the chain count from Section 5 of *Prime support along
generalized Pell chains* (16 December 2026), motivated by MathOverflow 507680. For
`a = A*f^2` and `b = B*g^2` with squarefree `A,B`, the norm-one units of the integral
quadratic order act on the coordinates `(f*x, g*y)`.

The main result `weighted_chain_cover` constructs a finite cover by distinct orbits from
the original coefficients alone. Each orbit has weight `3^k`, where `k` counts certain
primes of the common divisor of the scaled coordinates. The proof uses divisibility of
two-by-two determinants to distinguish the orbits. The bound concerns the number of
orbits. The transfer to a count of points requires an additional estimate on one orbit,
explicit in `count_of_chain_estimate`.
-/

@[expose] public section

open Finset

namespace SupportedPell

/-- Positive solutions with every prime of `x` dividing `a`. -/
def Supported (a b : ℕ) (c : ℤ) (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ (a : ℤ) * x ^ 2 - (b : ℤ) * y ^ 2 = c ∧
    ∀ p : ℕ, p.Prime → p ∣ x → p ∣ a

/-- Two scaled points belong to one orbit of the specified norm-one unit. -/
def SameChain (A B f g : ℕ) (ε : Pell.Solution₁ ((A : ℤ) * B)) (x y x' y' : ℕ) : Prop :=
  ∃ n : ℤ, (f : ℤ) * x' = (ε ^ n).x * (f * (x : ℤ)) + B * (ε ^ n).y * (g * (y : ℤ)) ∧
    (g : ℤ) * y' = A * (ε ^ n).y * (f * (x : ℤ)) + (ε ^ n).x * (g * (y : ℤ))

/-- The local factor in the table of Theorem 2, for `l = νₚ(a)` and `e = νₚ(|c|)`. -/
def localWeight (l e : ℕ) : ℕ :=
  if l = 0 then 2 else if l % 2 = 1 ∨ e < l then 1
  else if e % 2 = 1 then e - l + 1 else e - l + 3

/-- The product `W_a(c)`. -/
def weight (a : ℕ) (c : ℤ) : ℕ :=
  ∏ p ∈ c.natAbs.primeFactors, localWeight (a.factorization p) (c.natAbs.factorization p)

/-- Primes of the square part of `a` which still cost a factor of three.
Here `G = gcd(f*x, g*y)`. These are precisely the primes of positive even valuation `l`
in `a` for which `νₚ(|c|) = 2νₚ(G) ≥ l`. -/
def exceptional (a : ℕ) (c : ℤ) (G : ℕ) : Finset ℕ :=
  c.natAbs.primeFactors.filter fun p ↦
    0 < a.factorization p ∧ a.factorization p % 2 = 0 ∧
    a.factorization p ≤ c.natAbs.factorization p ∧
    c.natAbs.factorization p = 2 * G.factorization p

/-- Weighted number of distinct chains hit by supported solutions. The bound includes
a factor of at most two beyond the Euler product, only needed for even `c`. -/
theorem weighted_chain_bound {a b A B f g : ℕ} {c : ℤ}
    (ha : a = A * f ^ 2) (hb : b = B * g ^ 2) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a.Coprime b) (hA : Squarefree A) (hB : Squarefree B) (hc : c ≠ 0)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε)
    {ι : Type*} [Fintype ι] (x y : ι → ℕ)
    (hs : ∀ i, Supported a b c (x i) (y i))
    (sep : ∀ i j, SameChain A B f g ε (x i) (y i) (x j) (y j) → i = j) :
    (∑ i, 3 ^ (exceptional a c (Nat.gcd (f * x i) (g * y i))).card) ≤
      (if 2 ∣ c then 2 else 1) * weight a c := by
  sorry

/-- The second comparison in Theorem 2. -/
theorem weight_le_divisors (a : ℕ) {c : ℤ} (hc : c ≠ 0) :
    weight a c ≤ c.natAbs.divisors.card := by
  sorry

/-- For the original coefficients, all supported solutions are covered by finitely
many distinct scaled chains. The gcd is preserved and the weighted number of chains
is at most `W_a(c)` for odd `c` and `2 W_a(c)` for even `c`. -/
theorem weighted_chain_cover {a b : ℕ} {c : ℤ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a.Coprime b) (hd : ¬IsSquare (a * b)) (hc : c ≠ 0) :
    ∃ (A B f g : ℕ) (ε : Pell.Solution₁ ((A : ℤ) * B)) (S : Finset (ℕ × ℕ)),
      a = A * f ^ 2 ∧ b = B * g ^ 2 ∧ Squarefree A ∧ Squarefree B ∧ Pell.IsFundamental ε ∧
      (∀ z ∈ S, Supported a b c z.1 z.2) ∧
      (∀ z ∈ S, ∀ w ∈ S, SameChain A B f g ε z.1 z.2 w.1 w.2 → z = w) ∧
      (∀ x y, Supported a b c x y → ∃ z ∈ S, SameChain A B f g ε z.1 z.2 x y ∧
        Nat.gcd (f * z.1) (g * z.2) = Nat.gcd (f * x) (g * y)) ∧
      (∑ z ∈ S, 3 ^ (exceptional a c (Nat.gcd (f * z.1) (g * z.2))).card) ≤
        (if 2 ∣ c then 2 else 1) * weight a c := by
  sorry

/-- An exact orbit test. The determinant of the two points is divisible by `c`
if and only if one point is obtained from the other by a power of the unit.
The points here need not be primitive or supported. -/
theorem same_chain_iff_dvd {A B x y u v : ℕ} {c : ℤ}
    (hB : 0 < B) (hc : c ≠ 0) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 = c)
    (h' : (A : ℤ) * u ^ 2 - (B : ℤ) * v ^ 2 = c)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε) :
    SameChain A B 1 1 ε x y u v ↔ c ∣ (x : ℤ) * v - (u : ℤ) * y := by
  sorry

/-- For squarefree `a` the product counts two signs at each prime of `c` outside `a`. -/
theorem weight_squarefree {a : ℕ} (ha : Squarefree a) (c : ℤ) :
    weight a c = 2 ^ (c.natAbs.primeFactors \ a.primeFactors).card := by
  sorry

/-- Bound for all primitive chains with squarefree coefficients. Neither coordinate
is subject to a prime-support condition. This sharpens the factor six in Section 5. -/
theorem primitive_chains {A B : ℕ} {c : ℤ}
    (hab : A.Coprime B) (hA : Squarefree A) (hB : Squarefree B) (hc : c ≠ 0)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε)
    {ι : Type*} [Fintype ι] (x y : ι → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hnorm : ∀ i, (A : ℤ) * x i ^ 2 - (B : ℤ) * y i ^ 2 = c)
    (hprim : ∀ i, (x i).Coprime (y i))
    (sep : ∀ i j, SameChain A B 1 1 ε (x i) (y i) (x j) (y j) → i = j) :
    Fintype.card ι ≤ (if 2 ∣ c then 2 else 1) *
      2 ^ (c.natAbs.primeFactors \ A.primeFactors).card := by
  sorry

/-- Conditional transfer to a solution count. The separate input `hchain` bounds
supported points on each individual scaled orbit. It is not proved here. -/
theorem count_of_chain_estimate {a b A B f g : ℕ} {c : ℤ}
    (ha : a = A * f ^ 2) (hb : b = B * g ^ 2) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a.Coprime b) (hA : Squarefree A) (hB : Squarefree B) (hc : c ≠ 0)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε)
    (hchain : ∀ x y, Supported a b c x y → ∃ T : Finset (ℕ × ℕ),
      (∀ w, w ∈ T ↔ Supported a b c w.1 w.2 ∧ SameChain A B f g ε x y w.1 w.2) ∧
      T.card ≤ a.primeFactors.card + 100 * 3 ^ (exceptional a c (Nat.gcd (f * x) (g * y))).card) :
    ∃ U : Finset (ℕ × ℕ), (∀ w, w ∈ U ↔ Supported a b c w.1 w.2) ∧
      U.card ≤ (a.primeFactors.card + 100) * ((if 2 ∣ c then 2 else 1) * weight a c) := by
  sorry

end SupportedPell
