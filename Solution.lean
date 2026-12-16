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

section Arithmetic

variable {p : ℕ} [Fact p.Prime]

private lemma bound_val {a : ℤ} {n : ℕ} (ha : a ≠ 0) (h : (p : ℤ) ^ n ∣ a) :
    n ≤ padicValInt p a :=
  ((padicValInt_dvd_iff _ _).mp h).resolve_left ha

private lemma val_sub {a b : ℤ} (hab : a - b ≠ 0) :
    min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a - b) :=
  bound_val hab (dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _))
    ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _)))

private lemma val_cancel {a b : ℤ} {n : ℕ} (ha : a ≠ 0)
    (h : (p : ℤ) ^ (n + padicValInt p a) ∣ a * b) : (p : ℤ) ^ n ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have hm := bound_val (mul_ne_zero ha hb) h
  rw [padicValInt.mul ha hb] at hm
  exact (padicValInt_dvd_iff _ _).mpr (.inr (by omega))

private lemma val_norm {A X : ℤ} (hA : A ≠ 0) (hX : X ≠ 0) :
    padicValInt p (A * X ^ 2) = padicValInt p A + 2 * padicValInt p X := by
  rw [sq, padicValInt.mul hA (mul_ne_zero hX hX), padicValInt.mul hX hX, two_mul]

/-- At least two of the valuations of the two terms and their difference
attain the same minimum. -/
private lemma val_triple {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a - b = c) :
    let x := padicValInt p a
    let y := padicValInt p b
    let e := padicValInt p c
    (x = y ∧ x < e) ∨ min x y = e := by
  have h₁ := val_sub (p := p) (show a - b ≠ 0 by rwa [h])
  rw [h] at h₁
  have h₂ : min (padicValInt p c) (padicValInt p b) ≤ padicValInt p a := by
    apply bound_val ha
    rw [show a = c + b by omega]
    exact dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _))
  have h₃ : min (padicValInt p a) (padicValInt p c) ≤ padicValInt p b := by
    rw [show b = a - c by omega] at hb ⊢
    exact val_sub hb
  dsimp
  omega

private lemma val_two :
    padicValInt p 2 = if p = 2 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  split
  · rename_i h
    subst p
    exact padicValInt_self
  · rename_i h
    apply padicValInt.eq_zero_of_not_dvd
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h

/-- An odd prime allows two signs. At 2 a sign can leave one binary digit
undetermined, giving four possibilities. -/
private def mult (p : ℕ) := if p = 2 then 2 else 1

private lemma sign_dvd {e t : ℕ} {d s : ℤ} (hd : d + s ≠ 0)
    (hsum : padicValInt p (d + s) = 2 * t + (if p = 2 then 1 else 0))
    (hprod : (p : ℤ) ^ (e + 2 * t) ∣ d * s) :
    let r := e - (if p = 2 then 1 else 0)
    (p : ℤ) ^ r ∣ d ∨ (p : ℤ) ^ r ∣ s := by
  dsimp
  by_cases hd0 : d = 0
  · simp [hd0]
  by_cases hs0 : s = 0
  · simp [hs0]
  have h := bound_val (mul_ne_zero hd0 hs0) hprod
  rw [padicValInt.mul hd0 hs0] at h
  have h' : min (padicValInt p d) (padicValInt p s) ≤ padicValInt p (d + s) :=
    bound_val hd (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _)))
  rw [padicValInt_dvd_iff, padicValInt_dvd_iff]
  omega

private lemma lift_digit {p e : ℕ} {z : ℤ} (he : 0 < e)
    (hz : (p : ℤ) ^ (e - (if p = 2 then 1 else 0)) ∣ z) :
    ∃ d : ℕ, d < mult p ∧ (p : ℤ) ^ e ∣ z - p ^ (e - 1) * (d : ℤ) := by
  by_cases hp : p = 2
  · subst p
    simp only [ite_true, Nat.cast_ofNat] at hz ⊢
    obtain ⟨k, hk⟩ := hz
    obtain ⟨r, hr | hr⟩ := Int.even_or_odd' k
    · refine ⟨0, by decide, r, ?_⟩
      rw [hk, hr, ← Nat.sub_add_cancel he, pow_succ]
      simp
      ring
    · refine ⟨1, by decide, r, ?_⟩
      rw [hk, hr, ← Nat.sub_add_cancel he, pow_succ]
      simp
      ring
  · refine ⟨0, by simp [mult, hp], ?_⟩
    simpa [hp] using hz

end Arithmetic

section Digits

variable {p : ℕ} [Fact p.Prime]

private lemma lift_relative {e t : ℕ} {z Y : ℤ} (hte : t < e)
    (hY : Y ≠ 0) (hval : padicValInt p Y = t)
    (hz : (p : ℤ) ^ (e - (if p = 2 then 1 else 0)) ∣ z) :
    ∃ d : ℕ, d < mult p ∧ (p : ℤ) ^ e ∣ z - p ^ (e - t - 1) * (d : ℤ) * Y := by
  by_cases hp : p = 2
  · subst p
    obtain ⟨d, hd, hz'⟩ := lift_digit (by omega) hz
    have hv : (2 : ℤ) ^ (t + 1 - (if (2 : ℕ) = 2 then 1 else 0)) ∣ Y := by
      simpa [hval] using padicValInt_dvd (p := 2) Y
    obtain ⟨d', hd', hY'⟩ := lift_digit (Nat.succ_pos t) (p := 2) (by exact_mod_cast hv)
    simp only [Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hY' hz' ⊢
    have he : d' = 1 := by
      have hn : d' ≠ 0 := by
        intro he'
        simp [he'] at hY'
        have hb := bound_val (p := 2) hY hY'
        omega
      simp [mult] at hd'
      omega
    simp only [he, Nat.cast_one, mul_one] at hY'
    obtain ⟨r, hr⟩ := hz'
    obtain ⟨s, hs⟩ := hY'
    refine ⟨d, hd, r - d * s, ?_⟩
    have hr₁ : (2 : ℤ) ^ (e - t - 1) * 2 ^ t = 2 ^ (e - 1) := by
      rw [← pow_add, show e - t - 1 + t = e - 1 by omega]
    have hr₂ : (2 : ℤ) ^ (e - t - 1) * 2 ^ (t + 1) = 2 ^ e := by
      rw [← pow_add, show e - t - 1 + (t + 1) = e by omega]
    linear_combination hr - (2 : ℤ) ^ (e - t - 1) * d * hs - d * hr₁ - d * s * hr₂
  · refine ⟨0, by simp [mult, hp], ?_⟩
    simpa [hp] using hz

/-- A signed combination of the current point `(X,Y)` and a reference `(x,y)`. -/
private def cross (s : ℕ) (X Y x y : ℤ) := if s = 0 then X * y - x * Y else X * y + x * Y

private lemma get_digits {A B X Y x y c : ℤ} {e t : ℕ}
    (hA : A ≠ 0) (hAp : padicValInt p A = 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hy : y ≠ 0)
    (he : padicValInt p c = e) (ht : 2 * t < e)
    (hXt : padicValInt p X = t) (hYt : padicValInt p Y = t) (hyt : padicValInt p y = t)
    (h : A * X ^ 2 - B * Y ^ 2 = c) (h' : A * x ^ 2 - B * y ^ 2 = c) :
    ∃ s d : ℕ, s < 2 ∧ d < mult p ∧
      (p : ℤ) ^ e ∣ cross s X Y x y - p ^ (e - t - 1) * (d : ℤ) * Y := by
  let D := X * y - x * Y
  let S := X * y + x * Y
  have hsum : D + S = 2 * (X * y) := by unfold D S; ring
  have h0 : D + S ≠ 0 := by rw [hsum]; exact mul_ne_zero (by decide) (mul_ne_zero hX hy)
  have hval : padicValInt p (D + S) = 2 * t + (if p = 2 then 1 else 0) := by
    rw [hsum, padicValInt.mul (by decide) (mul_ne_zero hX hy), padicValInt.mul hX hy,
      val_two, hXt, hyt]
    omega
  have hprod : (p : ℤ) ^ (e + 2 * t) ∣ D * S := by
    apply val_cancel hA
    have heq : A * (D * S) = c * (y ^ 2 - Y ^ 2) := by
      unfold D S
      linear_combination y ^ 2 * h - Y ^ 2 * h'
    rw [hAp, add_zero, heq, pow_add, ← he, two_mul, pow_add]
    refine mul_dvd_mul (padicValInt_dvd _) (dvd_sub ?_ ?_)
    · rw [sq, ← hyt]
      exact mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _)
    · rw [sq, ← hYt]
      exact mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _)
  rcases sign_dvd h0 hval hprod with hd | hs
  · obtain ⟨d, h₁, h₂⟩ := lift_relative (by omega) hY hYt hd
    exact ⟨0, d, by decide, h₁, h₂⟩
  · obtain ⟨d, h₁, h₂⟩ := lift_relative (by omega) hY hYt hs
    exact ⟨1, d, by decide, h₁, h₂⟩

private lemma digits_match {s d e t : ℕ} {X Y X' Y' x y : ℤ}
    (hy : y ≠ 0) (hyt : padicValInt p y = t)
    (hY : padicValInt p Y = t) (hY' : padicValInt p Y' = t)
    (h : (p : ℤ) ^ e ∣ cross s X Y x y - p ^ (e - t - 1) * (d : ℤ) * Y)
    (h' : (p : ℤ) ^ e ∣ cross s X' Y' x y - p ^ (e - t - 1) * (d : ℤ) * Y') :
    (p : ℤ) ^ e ∣ X * Y' - X' * Y := by
  apply val_cancel hy
  have h₁ : (p : ℤ) ^ t ∣ Y := hY ▸ padicValInt_dvd Y
  have h₂ : (p : ℤ) ^ t ∣ Y' := hY' ▸ padicValInt_dvd Y'
  rw [hyt, pow_add]
  convert dvd_sub (mul_dvd_mul h h₂) (mul_dvd_mul h' h₁) using 1
  unfold cross
  split <;> ring

end Digits

/-! ### Allocating local labels

Write `r = νₚ(A)`, `s = νₚ(B)`, `x = νₚ(X)`, `y = νₚ(Y)`, `l = νₚ(a)` and `e = νₚ(c)`.
A low point has `r + 2*x < e`. Both coefficients must then be units and `x = y`.
At each such level we reserve two labels per digit. All high points can use
the same interval, whose length is three precisely at an exceptional prime.
-/

private structure Local (l e r s x y : ℕ) : Prop where
  pos : 0 < e
  ram : r + s ≤ 1
  par : r = l % 2
  unit : 0 < l → s = 0
  lower : l ≤ r + 2 * x
  supp : l = 0 → min x y = 0
  norm : (r + 2 * x = s + 2 * y ∧ r + 2 * x < e) ∨ min (r + 2 * x) (s + 2 * y) = e

private def cost (l e h : ℕ) : ℕ :=
  if 0 < l ∧ l % 2 = 0 ∧ l ≤ e ∧ e = 2 * h then 3 else 1

private def labels (p l e r x y u : ℕ) : Finset ℕ :=
  let z := if r + 2 * x < e then (r + 2 * x - l) * mult p + u
           else if l = 0 ∨ l % 2 = 1 then 0 else (e - l) * mult p
  Ico z (z + cost l e (min x y))

section Cases

variable {l e r s x y x' y' p u v : ℕ}

private lemma Local.low (h : Local l e r s x y) (hx : r + 2 * x < e) :
    r = 0 ∧ s = 0 ∧ x = y ∧ l % 2 = 0 ∧ (l = 0 → x = 0) ∧ cost l e (min x y) = 1 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  unfold cost
  split <;> omega

private lemma Local.high (h : Local l e r s x y) (hx : ¬r + 2 * x < e) :
    min (r + 2 * x) (s + 2 * y) = e ∧
      (l = 0 → s = 1) ∧ (0 < l → l % 2 = 0 → e % 2 = 0) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  omega

private lemma Local.capacity (h : Local l e r s x y) (hu : u < 2 * mult p) :
    labels p l e r x y u ⊆ range (mult p * localWeight l e) := by
  intro k hk
  simp only [labels, mem_Ico] at hk
  rw [mem_range]
  have hl := h.lower
  have he := h.pos
  by_cases hx : r + 2 * x < e
  · obtain ⟨hr, _, _, hpar, hs, hc⟩ := h.low hx
    simp only [hx, ite_true, hc] at hk
    unfold localWeight
    by_cases hp : p = 2 <;> simp only [mult, hp, ite_true, ite_false] at * <;>
      split_ifs <;> omega
  · obtain ⟨_, _, _⟩ := h.high hx
    simp only [hx, ite_false] at hk
    unfold cost at hk
    unfold localWeight
    by_cases hp : p = 2 <;> simp only [mult, hp, ite_true, ite_false] at * <;>
      split_ifs at * <;> omega

private lemma Local.separate (h : Local l e r s x y) (h' : Local l e r s x' y')
    (hu : u < 2 * mult p) (hv : v < 2 * mult p) {k : ℕ}
    (hk : k ∈ labels p l e r x y u) (hk' : k ∈ labels p l e r x' y' v) :
    (r + 2 * x < e ∧ x = x' ∧ u = v) ∨ (e ≤ x + y' ∧ e ≤ x' + y) := by
  simp only [labels, mem_Ico] at hk hk'
  have h₁ := h.lower
  have h₂ := h'.lower
  by_cases hx : r + 2 * x < e
  · obtain ⟨hr, hs, _, hpar, ht, hc⟩ := h.low hx
    simp only [hx, ite_true, hc] at hk
    by_cases hx' : r + 2 * x' < e
    · have hc' := (h'.low hx').2.2.2.2.2
      simp only [hx', ite_true, hc'] at hk'
      by_cases hp : p = 2 <;> simp [mult, hp] at hu hv hk hk' <;> omega
    · obtain ⟨hs', hpe⟩ := (h'.high hx').2
      simp only [hx', ite_false] at hk'
      by_cases hp : p = 2 <;> simp [mult, hp, hpar] at hu hk hk' <;>
        split_ifs at hk' <;> omega
  · obtain ⟨hm, hs', _⟩ := h.high hx
    by_cases hx' : r + 2 * x' < e
    · obtain ⟨_, hs, _, hpar, _, hc⟩ := h'.low hx'
      simp only [hx, ite_false] at hk
      simp only [hx', ite_true, hc] at hk'
      by_cases hp : p = 2 <;> simp [mult, hp, hpar] at hv hk hk' <;>
        split_ifs at hk <;> omega
    · have hm' := (h'.high hx').1
      have hr := h.ram
      omega

end Cases

section Encoding

variable {ι : Type*} [Nonempty ι] {p : ℕ} [Fact p.Prime]

private lemma encode {A B c : ℤ} {l e : ℕ} (X Y : ι → ℤ)
    (hA : A ≠ 0) (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0)
    (he : padicValInt p c = e)
    (hnorm : ∀ i, A * X i ^ 2 - B * Y i ^ 2 = c)
    (hloc : ∀ i, Local l e (padicValInt p A) (padicValInt p B)
        (padicValInt p (X i)) (padicValInt p (Y i))) :
    ∃ T : ι → Finset ℕ,
      (∀ i, (T i).card = cost l e (min (padicValInt p (X i)) (padicValInt p (Y i)))) ∧
      (∀ i, T i ⊆ range (mult p * localWeight l e)) ∧
      (∀ i j k, k ∈ T i → k ∈ T j → (p : ℤ) ^ e ∣ X i * Y j - X j * Y i) := by
  classical
  let r := padicValInt p A
  let x (i : ι) := padicValInt p (X i)
  let y (i : ι) := padicValInt p (Y i)
  let ref := Function.invFun x
  have href (i : ι) : x (ref (x i)) = x i := Function.invFun_eq ⟨i, rfl⟩
  have digits (i : ι) : ∃ s d : ℕ, s < 2 ∧ d < mult p ∧ (r + 2 * x i < e →
      (p : ℤ) ^ e ∣ cross s (X i) (Y i) (X (ref (x i))) (Y (ref (x i))) -
        p ^ (e - x i - 1) * (d : ℤ) * Y i) := by
    by_cases hi : r + 2 * x i < e
    · obtain ⟨hr, _, hxy, _⟩ := (hloc i).low hi
      have hj : r + 2 * x (ref (x i)) < e := by rwa [href i]
      have hy : y (ref (x i)) = x i := ((hloc _).low hj).2.2.1.symm.trans (href i)
      obtain ⟨s, d, hs, hd, hz⟩ :=
        get_digits hA hr (hX i) (hY i) (hY (ref (x i))) he (t := x i)
          (by omega) rfl hxy.symm hy (hnorm i) (hnorm _)
      exact ⟨s, d, hs, hd, fun _ ↦ hz⟩
    · exact ⟨0, 0, by decide, by unfold mult; split <;> decide, fun hi' ↦ False.elim (hi hi')⟩
  choose s d hs hd hz using digits
  let u (i : ι) := s i * mult p + d i
  have hu (i : ι) : u i < 2 * mult p := by
    have h₁ := hs i
    have h₂ := hd i
    unfold u
    by_cases hp : p = 2 <;> simp [mult, hp] at h₂ ⊢ <;> omega
  refine ⟨fun i ↦ labels p l e r (x i) (y i) (u i), ?_, ?_, ?_⟩
  · intro i
    simp [labels, Nat.card_Ico, x, y]
  · exact fun i ↦ (hloc i).capacity (hu i)
  intro i j k hi hj
  rcases (hloc i).separate (hloc j) (hu i) (hu j) hi hj with ⟨hi', hxx, huu⟩ | ⟨h₁, h₂⟩
  · change x i = x j at hxx
    have hj' : r + 2 * x j < e := by rwa [← hxx]
    have hsd : s i = s j ∧ d i = d j := by
      have hd₁ := hd i
      have hd₂ := hd j
      unfold u at huu
      by_cases hp : p = 2 <;> simp [mult, hp] at hd₁ hd₂ huu <;> omega
    have hr : r + 2 * x (ref (x i)) < e := by rw [href]; exact hi'
    have hy : y (ref (x i)) = x i := ((hloc _).low hr).2.2.1.symm.trans (href i)
    have ht := hz j hj'
    rw [← hsd.1, ← hsd.2, ← hxx] at ht
    exact digits_match (hY _) hy ((hloc i).low hi').2.2.1.symm
      (((hloc j).low hj').2.2.1.symm.trans hxx.symm) (hz i hi') ht
  · apply dvd_sub
    · exact (pow_dvd_pow _ h₁).trans (by
        rw [pow_add]
        exact
        mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
    · exact (pow_dvd_pow _ h₂).trans (by
        rw [pow_add]
        exact
        mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))

end Encoding

/-! ### Integral units and the orbit criterion -/

private lemma same_orbit {A B c X Y U V : ℤ}
    (hX : 0 < X) (hY : 0 < Y) (hU : 0 < U) (hV : 0 < V) (hB : 0 < B)
    (hc : c ≠ 0) (h : A * X ^ 2 - B * Y ^ 2 = c) (h' : A * U ^ 2 - B * V ^ 2 = c)
    {ε : Pell.Solution₁ (A * B)} (hε : Pell.IsFundamental ε)
    (hd : c ∣ X * V - U * Y) :
    ∃ n : ℤ, U = (ε ^ n).x * X + B * (ε ^ n).y * Y ∧
      V = A * (ε ^ n).y * X + (ε ^ n).x * Y := by
  obtain ⟨v, hv⟩ := hd
  let z := A * X * U - B * Y * V
  have hsq : z ^ 2 = c ^ 2 * (1 + A * B * v ^ 2) := by
    calc
      z ^ 2 = (A * X ^ 2 - B * Y ^ 2) * (A * U ^ 2 - B * V ^ 2) +
          A * B * (X * V - U * Y) ^ 2 := by unfold z; ring
      _ = _ := by rw [h, h', hv]; ring
  have hu : c ∣ z := by
    rw [← Int.natAbs_dvd_natAbs, ← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),
      ← Int.natAbs_pow, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs]
    exact ⟨_, hsq⟩
  obtain ⟨u, hu⟩ := hu
  have hnorm : u ^ 2 - A * B * v ^ 2 = 1 := by
    rw [hu, mul_pow] at hsq
    rw [mul_left_cancel₀ (pow_ne_zero _ hc) hsq]
    ring
  unfold z at hu
  have h₁ : U = u * X + B * v * Y := by
    apply mul_left_cancel₀ hc
    linear_combination X * hu + B * Y * hv - U * h
  have h₂ : V = A * v * X + u * Y := by
    apply mul_left_cancel₀ hc
    linear_combination A * X * hv + Y * hu - V * h
  have h₃ : X = u * U - B * v * V := by
    apply mul_left_cancel₀ hc
    linear_combination U * hu - B * V * hv - X * h'
  have hpos : 0 < u := by
    by_contra! hn
    rcases le_total 0 v with hv' | hv'
    · have hneg := sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hn hU.le).trans
        (mul_nonneg (mul_nonneg hB.le hv') hV.le))
      exact hX.not_ge (h₃.trans_le hneg)
    · have hneg := add_nonpos (mul_nonpos_of_nonpos_of_nonneg hn hX.le)
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le hv') hY.le)
      exact hU.not_ge (h₁.trans_le hneg)
  let η : Pell.Solution₁ (A * B) := .mk u v hnorm
  obtain ⟨n, hn | hn⟩ := hε.eq_zpow_or_neg_zpow η
  · exact ⟨n, by rw [← hn]; exact h₁, by rw [← hn]; exact h₂⟩
  · have hh : 0 < η.x := hpos
    rw [hn, Pell.Solution₁.x_neg] at hh
    exact False.elim ((neg_neg_of_pos (Pell.Solution₁.x_zpow_pos hε.x_pos n)).not_ge hh.le)

private lemma dvd_of_all {c z : ℤ} (hc : c ≠ 0)
    (hd : ∀ p ∈ c.natAbs.primeFactors, (p : ℤ) ^ c.natAbs.factorization p ∣ z) :
    c ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hpc : p ∣ c.natAbs := (dvd_pow_self _ hk0).trans hk
  have hh := hd p (Nat.mem_primeFactors.mpr ⟨hp, hpc, Int.natAbs_ne_zero.mpr hc⟩)
  rw [← Nat.cast_pow, Int.natCast_dvd] at hh
  have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc)).mp hk
  exact (pow_dvd_pow _ hle).trans hh

/-- Each point receives a box of labels. Boxes of points in distinct chains
are pairwise disjoint because an intersection forces divisibility at every prime. -/
private lemma boxes {ι : Type*} [Fintype ι] {c : ℤ} (hc : c ≠ 0) (X Y : ι → ℤ)
    (size : ι → ℕ → ℕ) (cap : ℕ → ℕ)
    (hcode : ∀ p ∈ c.natAbs.primeFactors, ∃ T : ι → Finset ℕ,
      (∀ i, (T i).card = size i p) ∧
      (∀ i, T i ⊆ range (cap p)) ∧
      (∀ i j k, k ∈ T i → k ∈ T j →
        (p : ℤ) ^ c.natAbs.factorization p ∣ X i * Y j - X j * Y i))
    (hsep : ∀ i j, c ∣ X i * Y j - X j * Y i → i = j) :
    ∑ i, ∏ p ∈ c.natAbs.primeFactors, size i p ≤ ∏ p ∈ c.natAbs.primeFactors, cap p := by
  classical
  choose! T hsize hcap hdet using hcode
  let P := c.natAbs.primeFactors
  let box (i : ι) := P.pi (β := fun _ ↦ ℕ) (fun p ↦ T p i)
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint box := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro f hi hj
    apply hij
    apply hsep
    apply dvd_of_all hc
    intro p hp
    exact hdet p hp i j (f p hp) (mem_pi.mp hi p hp) (mem_pi.mp hj p hp)
  have hbox (i : ι) : (box i).card = ∏ p ∈ P, size i p := by
    rw [show box i = P.pi (β := fun _ ↦ ℕ) (fun p ↦ T p i) by rfl, card_pi]
    exact prod_congr rfl fun p hp ↦ hsize p hp i
  calc
    _ = (univ.biUnion box).card := by
      rw [card_biUnion hdisj]
      exact sum_congr rfl fun i _ ↦ (hbox i).symm
    _ ≤ (P.pi (β := fun _ ↦ ℕ) (fun p ↦ range (cap p))).card := by
      apply card_le_card
      intro f hf
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hf
      exact mem_pi.mpr fun p hp ↦ hcap p hp i (mem_pi.mp hi p hp)
    _ = _ := by simp only [card_pi, card_range, P]

private lemma cast_val {p n : ℕ} (hp : p.Prime) :
    padicValInt p n = n.factorization p := by
  rw [padicValInt.of_nat, Nat.factorization_def n hp]

private lemma gcd_val {p X Y : ℕ} (hp : p.Prime) (hx : X ≠ 0) (hy : Y ≠ 0) :
    (Nat.gcd X Y).factorization p = min (padicValInt p X) (padicValInt p Y) := by
  rw [cast_val hp, cast_val hp, Nat.factorization_gcd hx hy, Finsupp.inf_apply]

private lemma local_facts {p A B f a X Y : ℕ} {c : ℤ}
    (hp : p ∈ c.natAbs.primeFactors) (ha : a = A * f ^ 2) (ha0 : 0 < a)
    (hab : a.Coprime B) (hA : Squarefree A) (hB : Squarefree B)
    (hx : 0 < X) (hy : 0 < Y) (hf : f ∣ X)
    (h : (A : ℤ) * X ^ 2 - (B : ℤ) * Y ^ 2 = c)
    (hs : p ∣ Nat.gcd X Y → p ∣ a) :
    Local (a.factorization p) (c.natAbs.factorization p)
      (padicValInt p A) (padicValInt p B) (padicValInt p X) (padicValInt p Y) := by
  obtain ⟨hp', hpc, hc⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hp'⟩
  have hA0 := hA.ne_zero
  have hB0 := hB.ne_zero
  have hf0 : f ≠ 0 := by rintro rfl; simp [ha] at ha0
  have hav : a.factorization p = A.factorization p + 2 * f.factorization p := by
    rw [ha, Nat.factorization_mul hA0 (pow_ne_zero _ hf0), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hA1 := (Nat.squarefree_iff_factorization_le_one hA0).mp hA p
  have hB1 := (Nat.squarefree_iff_factorization_le_one hB0).mp hB p
  have hunit : 0 < a.factorization p → B.factorization p = 0 := by
    intro hv
    have hpa := (hp'.dvd_iff_one_le_factorization ha0.ne').mpr hv
    exact Nat.factorization_eq_zero_of_not_dvd
      (hp'.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpa hab))
  have hfx : f.factorization p ≤ X.factorization p :=
    (Nat.factorization_le_iff_dvd hf0 hx.ne').mpr hf p
  refine ⟨(hp'.dvd_iff_one_le_factorization hc).mp hpc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cast_val hp', cast_val hp']
    omega
  · rw [cast_val hp']
    omega
  · rw [cast_val hp']
    exact hunit
  · rw [cast_val hp', cast_val hp']
    omega
  · intro hn
    rw [← gcd_val hp' hx.ne' hy.ne']
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hp₁ := (hp'.dvd_iff_one_le_factorization ha0.ne').mp (hs hd)
    omega
  · have hA' : (A : ℤ) ≠ 0 := by exact_mod_cast hA0
    have hB' : (B : ℤ) ≠ 0 := by exact_mod_cast hB0
    have hx' : (X : ℤ) ≠ 0 := by positivity
    have hy' : (Y : ℤ) ≠ 0 := by positivity
    have hv := val_triple (p := p) (mul_ne_zero hA' (pow_ne_zero _ hx'))
      (mul_ne_zero hB' (pow_ne_zero _ hy')) (Int.natAbs_ne_zero.mp hc) h
    dsimp only at hv
    rw [val_norm hA' hx', val_norm hB' hy'] at hv
    rw [Nat.factorization_def _ hp']
    exact hv

private lemma cost_prod (a : ℕ) (c : ℤ) (G : ℕ) :
    (∏ p ∈ c.natAbs.primeFactors,
      cost (a.factorization p) (c.natAbs.factorization p) (G.factorization p)) =
      3 ^ (exceptional a c G).card := by
  rw [← prod_const, exceptional, prod_filter]
  rfl

private lemma capacity_prod (a : ℕ) {c : ℤ} (hc : c ≠ 0) :
    (∏ p ∈ c.natAbs.primeFactors,
      mult p * localWeight (a.factorization p) (c.natAbs.factorization p)) =
      (if 2 ∣ c then 2 else 1) * weight a c := by
  rw [prod_mul_distrib, weight]
  have hm : (2 : ℕ) ∈ c.natAbs.primeFactors ↔ 2 ∣ c := by
    rw [Nat.mem_primeFactors, ← Int.natCast_dvd]
    simp [Nat.prime_two, Int.natAbs_ne_zero.mpr hc]
  unfold mult
  rw [prod_ite_eq' _ 2 (fun _ ↦ 2)]
  simp only [hm]

/-- It suffices to control the prime support of the common divisor
of the scaled coordinates. This also allows unrestricted primitive pairs. -/
private lemma core {A B f a : ℕ} {c : ℤ}
    (ha : a = A * f ^ 2) (ha0 : 0 < a) (hab : a.Coprime B)
    (hA : Squarefree A) (hB : Squarefree B) (hc : c ≠ 0)
    {ι : Type*} [Fintype ι] (X Y : ι → ℕ)
    (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) (hf : ∀ i, f ∣ X i)
    (hnorm : ∀ i, (A : ℤ) * X i ^ 2 - (B : ℤ) * Y i ^ 2 = c)
    (hs : ∀ i p, p.Prime → p ∣ Nat.gcd (X i) (Y i) → p ∣ a)
    (hsep : ∀ i j, c ∣ (X i : ℤ) * Y j - (X j : ℤ) * Y i → i = j) :
    (∑ i, 3 ^ (exceptional a c (Nat.gcd (X i) (Y i))).card) ≤
      (if 2 ∣ c then 2 else 1) * weight a c := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let size (i : ι) (p : ℕ) := cost (a.factorization p) (c.natAbs.factorization p)
      ((Nat.gcd (X i) (Y i)).factorization p)
    let cap (p : ℕ) := mult p * localWeight (a.factorization p) (c.natAbs.factorization p)
    rw [← capacity_prod a hc]
    simp_rw [← cost_prod]
    apply boxes hc (fun i ↦ (X i : ℤ)) (fun i ↦ (Y i : ℤ)) size cap _ hsep
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have : Fact p.Prime := ⟨hp'⟩
    have he : padicValInt p c = c.natAbs.factorization p :=
      (Nat.factorization_def _ hp').symm
    have hloc (i : ι) := local_facts hp ha ha0 hab hA hB (hx i) (hy i) (hf i)
      (hnorm i) (hs i p hp')
    obtain ⟨T, ht, hcap, hd⟩ :=
      encode (fun i ↦ (X i : ℤ)) (fun i ↦ (Y i : ℤ))
        (by exact_mod_cast hA.ne_zero) (fun i ↦ by exact_mod_cast (hx i).ne')
        (fun i ↦ by exact_mod_cast (hy i).ne') he hnorm hloc
    refine ⟨T, ?_, hcap, hd⟩
    intro i
    unfold size
    rw [gcd_val hp' (hx i).ne' (hy i).ne']
    exact ht i

section Orbit

variable {A B f g x y x' y' : ℕ} {ε : Pell.Solution₁ ((A : ℤ) * B)}

private lemma same_refl (A B f g : ℕ) (ε : Pell.Solution₁ ((A : ℤ) * B)) (x y : ℕ) :
    SameChain A B f g ε x y x y := by
  refine ⟨0, ?_, ?_⟩ <;> simp

private lemma same_symm (h : SameChain A B f g ε x y x' y') :
    SameChain A B f g ε x' y' x y := by
  obtain ⟨n, h₁, h₂⟩ := h
  refine ⟨-n, ?_, ?_⟩
  · rw [zpow_neg, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, h₁, h₂]
    linear_combination -(f : ℤ) * x * (ε ^ n).prop
  · rw [zpow_neg, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, h₁, h₂]
    linear_combination -(g : ℤ) * y * (ε ^ n).prop

private lemma gcd_dvd_of_same (h : SameChain A B f g ε x y x' y') :
    Nat.gcd (f * x) (g * y) ∣ Nat.gcd (f * x') (g * y') := by
  obtain ⟨n, h₁, h₂⟩ := h
  let d := Nat.gcd (f * x) (g * y)
  have hx : (d : ℤ) ∣ (f : ℤ) * x := by exact_mod_cast Nat.gcd_dvd_left (f * x) (g * y)
  have hy : (d : ℤ) ∣ (g : ℤ) * y := by exact_mod_cast Nat.gcd_dvd_right (f * x) (g * y)
  apply Nat.dvd_gcd
  · rw [← Int.natCast_dvd_natCast, Nat.cast_mul, h₁]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  · rw [← Int.natCast_dvd_natCast, Nat.cast_mul, h₂]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

private lemma gcd_of_same (h : SameChain A B f g ε x y x' y') :
    Nat.gcd (f * x) (g * y) = Nat.gcd (f * x') (g * y') :=
  Nat.dvd_antisymm (gcd_dvd_of_same h) (gcd_dvd_of_same (same_symm h))

end Orbit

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
  have hf : 0 < f := by
    by_contra! hn
    simp [ha, Nat.eq_zero_of_le_zero hn] at ha0
  have hg : 0 < g := by
    by_contra! hn
    simp [hb, Nat.eq_zero_of_le_zero hn] at hb0
  have hB0 : 0 < B := Nat.pos_of_ne_zero hB.ne_zero
  have hcop : a.Coprime B := Nat.Coprime.of_dvd_right (by rw [hb]; exact dvd_mul_right _ _) hab
  have hx (i : ι) := Nat.mul_pos hf (hs i).1
  have hy (i : ι) := Nat.mul_pos hg (hs i).2.1
  have hnorm (i : ι) :
      (A : ℤ) * (↑(f * x i) : ℤ) ^ 2 - (B : ℤ) * (↑(g * y i) : ℤ) ^ 2 = c := by
    have h := (hs i).2.2.1
    rw [ha, hb] at h
    push_cast at h ⊢
    linear_combination h
  apply core ha ha0 hcop hA hB hc (fun i ↦ f * x i) (fun i ↦ g * y i)
    hx hy (fun _ ↦ dvd_mul_right _ _) hnorm
  · intro i p hp hd
    rcases hp.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left _ _)) with hpf | hpx
    · rw [ha]
      exact dvd_mul_of_dvd_right (dvd_pow hpf (by decide : 2 ≠ 0)) _
    · exact (hs i).2.2.2 p hp hpx
  · intro i j hd
    apply sep
    have hh := same_orbit (by exact_mod_cast hx i) (by exact_mod_cast hy i)
      (by exact_mod_cast hx j) (by exact_mod_cast hy j) (by exact_mod_cast hB0)
      hc (hnorm i) (hnorm j) hε hd
    simpa only [SameChain, Nat.cast_mul] using hh

/-- All supported solutions are covered by finitely many distinct scaled chains.
The gcd, and hence the weight, is constant along each chain in the cover. -/
private theorem cover_fixed {a b A B f g : ℕ} {c : ℤ}
    (ha : a = A * f ^ 2) (hb : b = B * g ^ 2) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a.Coprime b) (hA : Squarefree A) (hB : Squarefree B) (hc : c ≠ 0)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Supported a b c z.1 z.2) ∧
      (∀ z ∈ S, ∀ w ∈ S, SameChain A B f g ε z.1 z.2 w.1 w.2 → z = w) ∧
      (∀ x y, Supported a b c x y → ∃ z ∈ S, SameChain A B f g ε z.1 z.2 x y ∧
        Nat.gcd (f * z.1) (g * z.2) = Nat.gcd (f * x) (g * y)) ∧
      (∑ z ∈ S, 3 ^ (exceptional a c (Nat.gcd (f * z.1) (g * z.2))).card) ≤
        (if 2 ∣ c then 2 else 1) * weight a c := by
  classical
  let good (z : ℕ × ℕ) := Supported a b c z.1 z.2
  let R (z w : ℕ × ℕ) := SameChain A B f g ε z.1 z.2 w.1 w.2
  let T (z : ℕ × ℕ) := 3 ^ (exceptional a c (Nat.gcd (f * z.1) (g * z.2))).card
  let M := (if 2 ∣ c then 2 else 1) * weight a c
  let ok (S : Finset (ℕ × ℕ)) :=
    (∀ z ∈ S, good z) ∧ (∀ z ∈ S, ∀ w ∈ S, R z w → z = w)
  have bound (S : Finset (ℕ × ℕ)) (h : ok S) : ∑ z ∈ S, T z ≤ M := by
    have hh := weighted_chain_bound ha hb ha0 hb0 hab hA hB hc hε
      (fun z : S ↦ z.1.1) (fun z : S ↦ z.1.2) (fun i ↦ h.1 i i.2)
      (fun i j hij ↦ Subtype.ext (h.2 i i.2 j j.2 hij))
    rw [sum_subtype S (fun _ ↦ Iff.rfl) T]
    exact hh
  let sizes (n : ℕ) := ∃ S : Finset (ℕ × ℕ), ok S ∧ S.card = n
  have hzero : sizes 0 := ⟨∅, by simp [ok]⟩
  obtain ⟨S, hs, hm⟩ := Nat.findGreatest_spec (Nat.zero_le M) hzero
  refine ⟨S, hs.1, hs.2, ?_, bound S hs⟩
  intro x y hxy
  let w := (x, y)
  suffices ∃ z ∈ S, R z w by
    obtain ⟨z, hz, hr⟩ := this
    exact ⟨z, hz, hr, gcd_of_same hr⟩
  by_contra! hn
  have hw : w ∉ S := fun hw' ↦ hn w hw' (same_refl _ _ _ _ _ _ _)
  have hins : ok (insert w S) := by
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hs.1 z hz
    · intro z hz v hv hrv
      rcases mem_insert.mp hz with rfl | hz <;> rcases mem_insert.mp hv with rfl | hv
      · rfl
      · exact (hn _ hv (same_symm hrv)).elim
      · exact (hn _ hz hrv).elim
      · exact hs.2 z hz v hv hrv
  have hle : (insert w S).card ≤ M := calc
    _ = ∑ _z ∈ insert w S, 1 := by simp
    _ ≤ ∑ z ∈ insert w S, T z := sum_le_sum fun _ _ ↦ Nat.one_le_pow _ _ (by decide)
    _ ≤ M := bound _ hins
  have hmax := Nat.le_findGreatest hle (show sizes _ from ⟨_, hins, rfl⟩)
  rw [card_insert_of_notMem hw] at hmax
  omega

/-- The second comparison in Theorem 2. -/
theorem weight_le_divisors (a : ℕ) {c : ℤ} (hc : c ≠ 0) :
    weight a c ≤ c.natAbs.divisors.card := by
  rw [weight, Nat.card_divisors (Int.natAbs_ne_zero.mpr hc)]
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨hp', hd, hc0⟩ := Nat.mem_primeFactors.mp hp
  have he := (hp'.dvd_iff_one_le_factorization hc0).mp hd
  unfold localWeight
  split_ifs <;> omega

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
  obtain ⟨f, A, ha, hA⟩ := exists_sq_mul_squarefree a
  obtain ⟨g, B, hb, hB⟩ := exists_sq_mul_squarefree b
  have ha' : a = A * f ^ 2 := ha.symm.trans (mul_comm _ _)
  have hb' : b = B * g ^ 2 := hb.symm.trans (mul_comm _ _)
  have hpos : 0 < (A : ℤ) * B := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hA.ne_zero) (Nat.pos_of_ne_zero hB.ne_zero)
  have hns : ¬IsSquare ((A : ℤ) * B) := by
    rw [← Nat.cast_mul, Int.isSquare_natCast_iff]
    rintro ⟨r, hr⟩
    apply hd
    refine ⟨r * f * g, ?_⟩
    rw [ha', hb', show r * f * g * (r * f * g) = r * r * f ^ 2 * g ^ 2 by ring, ← hr]
    ring
  obtain ⟨ε, hε⟩ := Pell.IsFundamental.exists_of_not_isSquare hpos hns
  obtain ⟨S, hs⟩ := cover_fixed ha' hb' ha0 hb0 hab hA hB hc hε
  exact ⟨A, B, f, g, ε, S, ha', hb', hA, hB, hε, hs⟩

/-- An exact orbit test. The determinant of the two points is divisible by `c`
if and only if one point is obtained from the other by a power of the unit.
The points here need not be primitive or supported. -/
theorem same_chain_iff_dvd {A B x y u v : ℕ} {c : ℤ}
    (hB : 0 < B) (hc : c ≠ 0) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : (A : ℤ) * x ^ 2 - (B : ℤ) * y ^ 2 = c)
    (h' : (A : ℤ) * u ^ 2 - (B : ℤ) * v ^ 2 = c)
    {ε : Pell.Solution₁ ((A : ℤ) * B)} (hε : Pell.IsFundamental ε) :
    SameChain A B 1 1 ε x y u v ↔ c ∣ (x : ℤ) * v - (u : ℤ) * y := by
  simp only [SameChain, Nat.cast_one, one_mul]
  constructor
  · rintro ⟨n, h₁, h₂⟩
    refine ⟨(ε ^ n).y, ?_⟩
    rw [h₁, h₂]
    linear_combination (ε ^ n).y * h
  · exact same_orbit (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hB) hc h h' hε

/-- For squarefree `a` the product counts two signs at each prime of `c` outside `a`. -/
theorem weight_squarefree {a : ℕ} (ha : Squarefree a) (c : ℤ) :
    weight a c = 2 ^ (c.natAbs.primeFactors \ a.primeFactors).card := by
  rw [weight, sdiff_eq_filter, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hle := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p
  by_cases hpa : p ∣ a
  · have hpos := (hp'.dvd_iff_one_le_factorization ha.ne_zero).mp hpa
    have he : a.factorization p = 1 := by omega
    simp [Nat.mem_primeFactors, hp', hpa, ha.ne_zero, localWeight, he]
  · simp [Nat.mem_primeFactors, hpa, localWeight, Nat.factorization_eq_zero_of_not_dvd hpa]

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
  have hA0 := Nat.pos_of_ne_zero hA.ne_zero
  have hB0 := Nat.pos_of_ne_zero hB.ne_zero
  have hsup (i : ι) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.gcd (x i) (y i)) : p ∣ A := by
    rw [(hprim i).gcd_eq_one] at hd
    exact (hp.not_dvd_one hd).elim
  have hsep (i j : ι) (hd : c ∣ (x i : ℤ) * y j - (x j : ℤ) * y i) : i = j := by
    apply sep
    have hh := same_orbit (by exact_mod_cast hx i) (by exact_mod_cast hy i)
      (by exact_mod_cast hx j) (by exact_mod_cast hy j) (by exact_mod_cast hB0)
      hc (hnorm i) (hnorm j) hε hd
    simpa only [SameChain, Nat.cast_one, one_mul] using hh
  have hh := core (f := 1) (by simp) hA0 hab hA hB hc x y hx hy (fun _ ↦ one_dvd _) hnorm
    hsup hsep
  have hempty (i : ι) : exceptional A c (Nat.gcd (x i) (y i)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨_, hpos, hpar, _⟩ := mem_filter.mp hp
    have hle := (Nat.squarefree_iff_factorization_le_one hA.ne_zero).mp hA p
    omega
  simpa [hempty, weight_squarefree hA] using hh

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
  classical
  obtain ⟨S, hs, _, hcover, hweight⟩ :=
    cover_fixed ha hb ha0 hb0 hab hA hB hc hε
  choose! T hT hsize using hchain
  let V (z : ℕ × ℕ) := T z.1 z.2
  let W (z : ℕ × ℕ) := 3 ^ (exceptional a c (Nat.gcd (f * z.1) (g * z.2))).card
  refine ⟨S.biUnion V, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨z, hz, hwz⟩ := mem_biUnion.mp hw
      exact ((hT _ _ (hs z hz) w).mp hwz).1
    · intro hw
      obtain ⟨z, hz, hzw, _⟩ := hcover _ _ hw
      exact mem_biUnion.mpr ⟨z, hz, (hT _ _ (hs z hz) w).mpr ⟨hw, hzw⟩⟩
  calc
    _ ≤ ∑ z ∈ S, (V z).card := card_biUnion_le
    _ ≤ ∑ z ∈ S, (a.primeFactors.card + 100) * W z := by
      apply sum_le_sum
      intro z hz
      apply (hsize _ _ (hs z hz)).trans
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 3 (by decide))) _
    _ = (a.primeFactors.card + 100) * ∑ z ∈ S, W z := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hweight

end SupportedPell
