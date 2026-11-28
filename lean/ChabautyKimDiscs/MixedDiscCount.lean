module

public import ChabautyKimDiscs.PolylogBoxEstimate
import Mathlib.Tactic

/-!
# Mixed relation root bound over `𝔽_p` (Lemma 3.1)

This file proves Lemma 3.1 (`lem:mixed-disc-count`) of the paper end-to-end in Lean 4:
given any nonzero polynomial `R(X, y_1, …, y_n) ∈ 𝔽_p[X, y_1, …, y_n]` of `X`-degree at most
`h` and total `y`-degree at most `d`, we construct an auxiliary polynomial
`Φ(X, W, y_1, …, y_n)` via linear algebra whose derivatives modulo `R` at `W = X` vanish to
order `r`, prove `F(X) = Φ(X, X^p, ℓ_1(X), …, ℓ_n(X)) ≠ 0` via Corollary 2.1
(`PolylogBoxEstimate.polylog_box_not_dvd_X_pow_p`), establish multiplicity at least `r` at
every root `a ∈ 𝔽_p \ {0, 1}` of `R(a, ℓ(a)) = 0`, and conclude the explicit root bound
`S.card * r ≤ A + p * B + (p - 1) * t` together with the uniform `O_{n,h,d}(p^{1 - 1/(2n)})`
bound for `n ≥ 2`.
-/

public section

namespace ChabautyKimDiscs.MixedDiscCount

open Polynomial ChabautyKimDiscs.PolylogZeroEstimate ChabautyKimDiscs.PolylogBoxEstimate

/-- Variables `(X, W, y_1, …, y_{n+1})` for the auxiliary polynomial `Φ`. -/
abbrev Var (n : ℕ) := Fin 2 ⊕ Fin (n + 1)

/-- The `X` variable in `Var n`. -/
@[expose] def varX {n : ℕ} : Var n := Sum.inl 0

/-- The Frobenius variable `W` in `Var n`. -/
@[expose] def varW {n : ℕ} : Var n := Sum.inl 1

/-- The `i`-th polylogarithm variable `y_{i+1}` in `Var n`. -/
@[expose] def varY {n : ℕ} (i : Fin (n + 1)) : Var n := Sum.inr i

/-- Variables `(X, y_1, …, y_{n+1})` for the relation `R`. -/
abbrev XYVar (n : ℕ) := Option (Fin (n + 1))

/-- Substitute `X ↦ X`, `W ↦ X^p`, `y_i ↦ ℓ_i(X)` into `Φ(X, W, y)`. -/
@[expose] noncomputable def evalPolylog (p n : ℕ) [Fact p.Prime] :
    MvPolynomial (Var n) (ZMod p) →ₐ[ZMod p] Polynomial (ZMod p) :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl 0 => Polynomial.X
    | Sum.inl 1 => Polynomial.X ^ p
    | Sum.inr i => finiteLi p (i.val + 1)

/-- Set `W = X` in `Φ(X, W, y)`, producing a polynomial in `(X, y_1, …, y_{n+1})`. -/
@[expose] noncomputable def collapseW (p n : ℕ) [Fact p.Prime] :
    MvPolynomial (Var n) (ZMod p) →ₐ[ZMod p] MvPolynomial (XYVar n) (ZMod p) :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl 0 => MvPolynomial.X none
    | Sum.inl 1 => MvPolynomial.X none
    | Sum.inr i => MvPolynomial.X (some i)

/-- Evaluate `R(X, y_1, …, y_{n+1})` at `(a, ℓ_1(a), …, ℓ_{n+1}(a))` for `a ∈ 𝔽_p`. -/
@[expose] noncomputable def evalAt (p n : ℕ) [Fact p.Prime] (a : ZMod p) :
    MvPolynomial (XYVar n) (ZMod p) →ₐ[ZMod p] ZMod p :=
  MvPolynomial.aeval fun v =>
    match v with
    | none => a
    | some i => (finiteLi p (i.val + 1)).eval a

private lemma eval_evalPolylog_eq_evalAt_collapseW (p n : ℕ) [Fact p.Prime]
    (a : ZMod p) (Φ : MvPolynomial (Var n) (ZMod p)) :
    (evalPolylog p n Φ).eval a = evalAt p n a (collapseW p n Φ) := by
  let lhs : MvPolynomial (Var n) (ZMod p) →ₐ[ZMod p] ZMod p :=
    (Polynomial.aeval a).comp (evalPolylog p n)
  let rhs : MvPolynomial (Var n) (ZMod p) →ₐ[ZMod p] ZMod p :=
    (evalAt p n a).comp (collapseW p n)
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with i | j
    · fin_cases i
      · simp [lhs, rhs, evalPolylog, collapseW, evalAt]
      · simp [lhs, rhs, evalPolylog, collapseW, evalAt, ZMod.pow_card]
    · simp [lhs, rhs, evalPolylog, collapseW, evalAt]
  simpa [lhs, rhs] using AlgHom.congr_fun heq Φ

/-- The univariate differential operator `D F = X (1 - X) F'`. -/
@[expose] noncomputable def DPoly {p : ℕ} [Fact p.Prime] (F : Polynomial (ZMod p)) :
    Polynomial (ZMod p) :=
  Polynomial.X * (1 - Polynomial.X) * F.derivative

private lemma DPoly_add {p : ℕ} [Fact p.Prime] (F G : Polynomial (ZMod p)) :
    DPoly (F + G) = DPoly F + DPoly G := by
  simp [DPoly, mul_add]

private lemma DPoly_mul {p : ℕ} [Fact p.Prime] (F G : Polynomial (ZMod p)) :
    DPoly (F * G) = DPoly F * G + F * DPoly G := by
  simp only [DPoly, Polynomial.derivative_mul]
  ring

private lemma DPoly_C {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    DPoly (Polynomial.C c) = 0 := by
  simp [DPoly]

/-- The Ghosh–Ward derivation `δ` on `𝔽_p[X, W, y_1, …, y_{n+1}]`. -/
@[expose] noncomputable def delta {p n : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p)) : MvPolynomial (Var n) (ZMod p) :=
  MvPolynomial.X varX * (1 - MvPolynomial.X varX) * MvPolynomial.pderiv varX Φ +
  (MvPolynomial.X varX - MvPolynomial.X varW) * MvPolynomial.pderiv (varY 0) Φ +
  (1 - MvPolynomial.X varX) *
    ∑ k : Fin n, MvPolynomial.X (varY k.castSucc) * MvPolynomial.pderiv (varY k.succ) Φ

private lemma delta_add {p n : ℕ} [Fact p.Prime] (Φ Ψ : MvPolynomial (Var n) (ZMod p)) :
    delta (Φ + Ψ) = delta Φ + delta Ψ := by
  simp only [delta, map_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma delta_smul {p n : ℕ} [Fact p.Prime] (c : ZMod p)
    (Φ : MvPolynomial (Var n) (ZMod p)) :
    delta (c • Φ) = c • delta Φ := by
  have hp (v : Var n) : MvPolynomial.pderiv v (c • Φ) = c • MvPolynomial.pderiv v Φ := by
    rw [Algebra.smul_def, Derivation.leibniz, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C,
      smul_zero, add_zero, smul_eq_mul, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  simp only [delta, hp, smul_add, mul_smul_comm, ← Finset.smul_sum]

private lemma delta_mul {p n : ℕ} [Fact p.Prime] (Φ Ψ : MvPolynomial (Var n) (ZMod p)) :
    delta (Φ * Ψ) = delta Φ * Ψ + Φ * delta Ψ := by
  simp only [delta, Derivation.leibniz, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  have hsum :
      ∑ k : Fin n,
        (1 - MvPolynomial.X varX) * (MvPolynomial.X (varY k.castSucc) *
          (Φ * (MvPolynomial.pderiv (varY k.succ)) Ψ)) +
      ∑ k : Fin n,
        (1 - MvPolynomial.X varX) * (MvPolynomial.X (varY k.castSucc) *
          (Ψ * (MvPolynomial.pderiv (varY k.succ)) Φ)) =
      ∑ k : Fin n,
        (1 - MvPolynomial.X varX) * (MvPolynomial.X (varY k.castSucc) *
          (MvPolynomial.pderiv (varY k.succ)) Φ) * Ψ +
      ∑ k : Fin n,
        Φ * ((1 - MvPolynomial.X varX) * (MvPolynomial.X (varY k.castSucc) *
          (MvPolynomial.pderiv (varY k.succ)) Ψ)) := by
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  linear_combination hsum

private lemma delta_C {p n : ℕ} [Fact p.Prime] (c : ZMod p) :
    delta (n := n) (MvPolynomial.C c : MvPolynomial (Var n) (ZMod p)) = 0 := by
  simp [delta]

private lemma evalPolylog_delta (p n : ℕ) [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p)) :
    evalPolylog p n (delta Φ) = DPoly (evalPolylog p n Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    simp [delta_C, DPoly_C]
  | add f g hf hg =>
    rw [delta_add, map_add, map_add, DPoly_add, hf, hg]
  | mul_X f v ih =>
    rw [delta_mul, map_add, map_mul, map_mul, map_mul, DPoly_mul, ih]
    congr 1
    congr 1
    rcases v with i | j
    · fin_cases i
      · simp [delta, evalPolylog, DPoly, varX, varW, varY, MvPolynomial.pderiv_X]
      · have hdp : ((Polynomial.X : Polynomial (ZMod p)) ^ p).derivative = 0 := by
          simp [Polynomial.derivative_pow, CharP.cast_eq_zero]
        simp [delta, evalPolylog, DPoly, varX, varW, varY, MvPolynomial.pderiv_X, hdp]
    · refine Fin.cases ?_ (fun k => ?_) j
      · have hzero_sum :
            ∑ m : Fin n, MvPolynomial.X (varY m.castSucc) *
              (MvPolynomial.pderiv (varY m.succ)
                (MvPolynomial.X (varY (0 : Fin (n + 1))) : MvPolynomial (Var n) (ZMod p))) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hne : (varY (0 : Fin (n + 1)) : Var n) ≠ varY m.succ := fun h =>
            Fin.succ_ne_zero m (Sum.inr.inj h).symm
          simp [MvPolynomial.pderiv_X, hne]
        have hpx : MvPolynomial.pderiv varX
            (MvPolynomial.X (varY (0 : Fin (n + 1))) : MvPolynomial (Var n) (ZMod p)) = 0 := by
          have hne : (varY (0 : Fin (n + 1)) : Var n) ≠ varX := by intro h; cases h
          simp [MvPolynomial.pderiv_X, hne]
        have hpy0 : MvPolynomial.pderiv (varY 0)
            (MvPolynomial.X (varY (0 : Fin (n + 1))) : MvPolynomial (Var n) (ZMod p)) = 1 := by
          simp [MvPolynomial.pderiv_X]
        change evalPolylog p n (delta (MvPolynomial.X (varY 0))) =
          DPoly (evalPolylog p n (MvPolynomial.X (varY 0)))
        rw [delta, hpx, hpy0, hzero_sum]
        simp only [mul_zero, zero_add, mul_one, add_zero, map_sub, evalPolylog,
          MvPolynomial.aeval_X, varX, varW, varY, Fin.val_zero, DPoly]
        exact (finiteLi_first p).symm
      · have hpx : MvPolynomial.pderiv varX
            (MvPolynomial.X (varY k.succ) : MvPolynomial (Var n) (ZMod p)) = 0 := by
          have hne : (varY k.succ : Var n) ≠ varX := by intro h; cases h
          simp [MvPolynomial.pderiv_X, hne]
        have hpy0 : MvPolynomial.pderiv (varY 0)
            (MvPolynomial.X (varY k.succ) : MvPolynomial (Var n) (ZMod p)) = 0 := by
          have hne : (varY k.succ : Var n) ≠ varY 0 := fun h =>
            Fin.succ_ne_zero k (Sum.inr.inj h)
          simp [MvPolynomial.pderiv_X, hne]
        have hsum :
            ∑ m : Fin n, MvPolynomial.X (varY m.castSucc) *
              (MvPolynomial.pderiv (varY m.succ)
                (MvPolynomial.X (varY k.succ) : MvPolynomial (Var n) (ZMod p))) =
            MvPolynomial.X (varY k.castSucc) := by
          rw [Finset.sum_eq_single k]
          · simp [MvPolynomial.pderiv_X]
          · intro m _ hne
            have : (varY k.succ : Var n) ≠ varY m.succ := fun h =>
              hne (Fin.succ_injective _ (Sum.inr.inj h)).symm
            simp [MvPolynomial.pderiv_X, this]
          · intro h; exact absurd (Finset.mem_univ k) h
        change evalPolylog p n (delta (MvPolynomial.X (varY k.succ))) =
          DPoly (evalPolylog p n (MvPolynomial.X (varY k.succ)))
        rw [delta, hpx, hpy0, hsum]
        simp only [mul_zero, zero_add, map_mul, map_sub, map_one, evalPolylog,
          MvPolynomial.aeval_X, varX, varY, Fin.val_castSucc, Fin.val_succ, DPoly]
        have hstep := finiteLi_step p (k.val + 1)
        linear_combination -(1 - Polynomial.X) * hstep

private lemma evalPolylog_delta_iter (p n : ℕ) [Fact p.Prime] (j : ℕ)
    (Φ : MvPolynomial (Var n) (ZMod p)) :
    evalPolylog p n (delta^[j] Φ) = DPoly^[j] (evalPolylog p n Φ) := by
  induction j generalizing Φ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, evalPolylog_delta]

/-- Linear-map wrapper for `delta`. -/
private noncomputable def deltaLin (p n : ℕ) [Fact p.Prime] :
    MvPolynomial (Var n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Var n) (ZMod p) where
  toFun := delta
  map_add' := delta_add
  map_smul' := delta_smul

private lemma pderiv_support_bound {σ : Type*} {R : Type*} [CommSemiring R]
    (v : σ) (Φ : MvPolynomial σ R) {d : σ →₀ ℕ} (hd : d ∈ (MvPolynomial.pderiv v Φ).support) :
    d + Finsupp.single v 1 ∈ Φ.support := by
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)

private lemma X_mul_support_bound {σ : Type*} {R : Type*} [CommSemiring R]
    (v : σ) (Φ : MvPolynomial σ R) {d : σ →₀ ℕ} (hd : d ∈ (MvPolynomial.X v * Φ).support) :
    v ∈ d.support ∧ d - Finsupp.single v 1 ∈ Φ.support := by
  classical
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [mul_comm, MvPolynomial.coeff_mul_X'] at hne
  by_cases hv : v ∈ d.support
  · rw [ite_eq_left hv] at hne
    exact ⟨hv, MvPolynomial.mem_support_iff.mpr hne⟩
  · rw [ite_eq_right hv] at hne
    exact absurd rfl hne

private def InTotalXW {n : ℕ} (E t : ℕ) (d : Var n →₀ ℕ) : Prop :=
  d varX + d varW ≤ E ∧ ∑ i : Fin (n + 1), d (varY i) ≤ t

private lemma delta_inTotalXW {p n E t : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hΦ : ∀ d ∈ Φ.support, InTotalXW E t d) :
    ∀ d ∈ (delta Φ).support, InTotalXW (E + 1) t d := by
  intro d hd
  let sx : Var n →₀ ℕ := Finsupp.single varX 1
  let sw : Var n →₀ ℕ := Finsupp.single varW 1
  let sy0 : Var n →₀ ℕ := Finsupp.single (varY 0) 1
  have h1 : d ∈ (MvPolynomial.X varX * (1 - MvPolynomial.X varX) *
        MvPolynomial.pderiv varX Φ).support ∨
      d ∈ ((MvPolynomial.X varX - MvPolynomial.X varW) *
        MvPolynomial.pderiv (varY 0) Φ).support ∨
      d ∈ ((1 - MvPolynomial.X varX) *
        ∑ k : Fin n, MvPolynomial.X (varY k.castSucc) *
          MvPolynomial.pderiv (varY k.succ) Φ).support := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  rcases h1 with hA | hB | hC
  · have hrew :
        MvPolynomial.X varX * (1 - MvPolynomial.X varX) * MvPolynomial.pderiv varX Φ =
        MvPolynomial.X varX * MvPolynomial.pderiv varX Φ +
          -(MvPolynomial.X varX * (MvPolynomial.X varX * MvPolynomial.pderiv varX Φ)) := by
      ring
    rw [hrew] at hA
    rcases Finset.mem_union.mp (MvPolynomial.support_add hA) with hA1 | hA2
    · obtain ⟨hvx, hsub⟩ := X_mul_support_bound varX _ hA1
      have horig := hΦ _ (pderiv_support_bound varX Φ hsub)
      have hdx : 1 ≤ d varX := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvx)
      have hxw : (d - sx + sx) varX = d varX := by simp [sx]; omega
      have hww : (d - sx + sx) varW = d varW := by simp [sx, varX, varW]
      have hy : ∀ i, (d - sx + sx) (varY i) = d (varY i) := fun i => by simp [sx, varX, varY]
      rcases horig with ⟨hE, ht⟩
      change (d - sx + sx) varX + (d - sx + sx) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d - sx + sx) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      simp_rw [hy] at ht
      exact ⟨by omega, ht⟩
    · rw [MvPolynomial.support_neg] at hA2
      obtain ⟨hvx1, hsub1⟩ := X_mul_support_bound varX _ hA2
      obtain ⟨hvx2, hsub2⟩ := X_mul_support_bound varX _ hsub1
      have horig := hΦ _ (pderiv_support_bound varX Φ hsub2)
      have hd1 : 1 ≤ d varX := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvx1)
      have hd2 : 1 ≤ (d - sx) varX :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvx2)
      simp only [sx, Finsupp.tsub_apply, Finsupp.single_eq_same] at hd2
      have hxw : (d - sx - sx + sx) varX = d varX - 1 := by simp [sx]; omega
      have hww : (d - sx - sx + sx) varW = d varW := by simp [sx, varX, varW]
      have hy : ∀ i, (d - sx - sx + sx) (varY i) = d (varY i) :=
        fun i => by simp [sx, varX, varY]
      rcases horig with ⟨hE, ht⟩
      change (d - sx - sx + sx) varX + (d - sx - sx + sx) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d - sx - sx + sx) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      simp_rw [hy] at ht
      exact ⟨by omega, ht⟩
  · have hrew :
        (MvPolynomial.X varX - MvPolynomial.X varW) * MvPolynomial.pderiv (varY 0) Φ =
        MvPolynomial.X varX * MvPolynomial.pderiv (varY 0) Φ +
          -(MvPolynomial.X varW * MvPolynomial.pderiv (varY 0) Φ) := by
      ring
    rw [hrew] at hB
    rcases Finset.mem_union.mp (MvPolynomial.support_add hB) with hB1 | hB2
    · obtain ⟨hvx, hsub⟩ := X_mul_support_bound varX _ hB1
      have horig := hΦ _ (pderiv_support_bound (varY 0) Φ hsub)
      have hd1 : 1 ≤ d varX := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvx)
      have hxw : (d - sx + sy0) varX = d varX - 1 := by simp [sx, sy0, varX, varY]
      have hww : (d - sx + sy0) varW = d varW := by simp [sx, sy0, varX, varW, varY]
      rcases horig with ⟨hE, ht⟩
      change (d - sx + sy0) varX + (d - sx + sy0) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d - sx + sy0) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      have hyle : ∑ i : Fin (n + 1), d (varY i) ≤
          ∑ i : Fin (n + 1), (d - sx + sy0) (varY i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp [sx, sy0, varX, varY]
      exact ⟨by omega, hyle.trans ht⟩
    · rw [MvPolynomial.support_neg] at hB2
      obtain ⟨hvw, hsub⟩ := X_mul_support_bound varW _ hB2
      have horig := hΦ _ (pderiv_support_bound (varY 0) Φ hsub)
      have hd1 : 1 ≤ d varW := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvw)
      have hxw : (d - sw + sy0) varX = d varX := by simp [sw, sy0, varX, varW, varY]
      have hww : (d - sw + sy0) varW = d varW - 1 := by simp [sw, sy0, varW, varY]
      rcases horig with ⟨hE, ht⟩
      change (d - sw + sy0) varX + (d - sw + sy0) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d - sw + sy0) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      have hyle : ∑ i : Fin (n + 1), d (varY i) ≤
          ∑ i : Fin (n + 1), (d - sw + sy0) (varY i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp [sw, sy0, varW, varY]
      exact ⟨by omega, hyle.trans ht⟩
  · have hstep_sum :
        ∀ d' ∈ (∑ k : Fin n, MvPolynomial.X (varY k.castSucc) *
          MvPolynomial.pderiv (varY k.succ) Φ).support, InTotalXW E t d' := by
      intro d' hd'
      obtain ⟨k, _, hdk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
      obtain ⟨hvy, hsub⟩ := X_mul_support_bound (varY k.castSucc) _ hdk
      have horig := hΦ _ (pderiv_support_bound (varY k.succ) Φ hsub)
      have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
      have hd1 : 1 ≤ d' (varY k.castSucc) :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvy)
      let sc : Var n →₀ ℕ := Finsupp.single (varY k.castSucc) 1
      let ss : Var n →₀ ℕ := Finsupp.single (varY k.succ) 1
      have hxw : (d' - sc + ss) varX = d' varX := by simp [sc, ss, varX, varY]
      have hww : (d' - sc + ss) varW = d' varW := by simp [sc, ss, varW, varY]
      rcases horig with ⟨hE, ht⟩
      change (d' - sc + ss) varX + (d' - sc + ss) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d' - sc + ss) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      have hysum :
          ∑ i : Fin (n + 1), (d' - sc + ss) (varY i) =
          ∑ i : Fin (n + 1), d' (varY i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
          ← Finset.add_sum_erase _ (fun i : Fin (n + 1) => d' (varY i)) (Finset.mem_univ k.succ)]
        have hmem : k.castSucc ∈ Finset.univ.erase k.succ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem,
          ← Finset.add_sum_erase _ (fun i : Fin (n + 1) => d' (varY i)) hmem]
        have h1 : (d' - sc + ss) (varY k.succ) = d' (varY k.succ) + 1 := by
          simp [sc, ss, varY, hne]
        have h2 : (d' - sc + ss) (varY k.castSucc) = d' (varY k.castSucc) - 1 := by
          simp [sc, ss, varY, hne.symm]
        have hrest :
            ∑ i ∈ (Finset.univ.erase k.succ).erase k.castSucc,
              (d' - sc + ss) (varY i) =
            ∑ i ∈ (Finset.univ.erase k.succ).erase k.castSucc, d' (varY i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi1 := (Finset.mem_erase.mp hi).1
          have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [sc, ss, varY, Ne.symm hi1, Ne.symm hi2]
        rw [h1, h2, hrest]
        omega
      rw [hysum] at ht
      exact ⟨hE, ht⟩
    set S := ∑ k : Fin n, MvPolynomial.X (varY k.castSucc) * MvPolynomial.pderiv (varY k.succ) Φ
    have hrew : (1 - MvPolynomial.X varX) * S = S + -(MvPolynomial.X varX * S) := by ring
    rw [hrew] at hC
    rcases Finset.mem_union.mp (MvPolynomial.support_add hC) with hC1 | hC2
    · obtain ⟨hE, ht⟩ := hstep_sum d hC1
      exact ⟨by omega, ht⟩
    · rw [MvPolynomial.support_neg] at hC2
      obtain ⟨hvx, hsub⟩ := X_mul_support_bound varX _ hC2
      obtain ⟨hE, ht⟩ := hstep_sum _ hsub
      have hd1 : 1 ≤ d varX := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvx)
      have hxw : (d - sx) varX = d varX - 1 := by simp [sx]
      have hww : (d - sx) varW = d varW := by simp [sx, varX, varW]
      have hy : ∀ i, (d - sx) (varY i) = d (varY i) := fun i => by simp [sx, varX, varY]
      change (d - sx) varX + (d - sx) varW ≤ E at hE
      change ∑ i : Fin (n + 1), (d - sx) (varY i) ≤ t at ht
      rw [hxw, hww] at hE
      simp_rw [hy] at ht
      exact ⟨by omega, ht⟩

private lemma delta_iter_inTotalXW {p n E t : ℕ} [Fact p.Prime] (j : ℕ)
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hΦ : ∀ d ∈ Φ.support, InTotalXW E t d) :
    ∀ d ∈ (delta^[j] Φ).support, InTotalXW (E + j) t d := by
  induction j with
  | zero => simpa using hΦ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simpa [Nat.add_assoc] using delta_inTotalXW (delta^[j] Φ) ih

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private def InXYBox {n : ℕ} (E t : ℕ) (d : XYVar n →₀ ℕ) : Prop :=
  d none ≤ E ∧ ∑ i : Fin (n + 1), d (some i) ≤ t

private lemma collapseW_inXYBox {p n E t : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hΦ : ∀ d ∈ Φ.support, InTotalXW E t d) :
    ∀ d ∈ (collapseW p n Φ).support, InXYBox E t d := by
  classical
  have hrepr : collapseW p n Φ =
      ∑ m ∈ Φ.support,
        MvPolynomial.monomial
          (Finsupp.single (none : XYVar n) (m varX + m varW) +
            ∑ i : Fin (n + 1), Finsupp.single (some i) (m (varY i)))
          (Φ.coeff m) := by
    conv_lhs => rw [Φ.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : collapseW p n (MvPolynomial.C (Φ.coeff m)) = MvPolynomial.C (Φ.coeff m) := by
      simp [collapseW]
    rw [hC, map_finsuppProd]
    simp only [map_pow]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
      Fin.prod_univ_two]
    simp only [collapseW, MvPolynomial.aeval_X, ← pow_add]
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
    congr 1
    · simp [varX, varW]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hval :
          (Finsupp.single (none : XYVar n) (m varX + m varW) +
            ∑ j : Fin (n + 1), Finsupp.single (some j) (m (varY j))) (some i) = m (varY i) := by
        simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false,
          zero_add, finsupp_sum_apply, Option.some.injEq]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hval]
      rfl
  intro d hd
  rw [hrepr] at hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have hdeq : d = Finsupp.single (none : XYVar n) (m varX + m varW) +
      ∑ i : Fin (n + 1), Finsupp.single (some i) (m (varY i)) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdm)
  obtain ⟨hE, ht⟩ := hΦ m hm
  subst hdeq
  constructor
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply,
      Finsupp.single_apply, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
    exact hE
  · have hy (i : Fin (n + 1)) :
        (Finsupp.single (none : XYVar n) (m varX + m varW) +
          ∑ j : Fin (n + 1), Finsupp.single (some j) (m (varY j))) (some i) = m (varY i) := by
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false,
        zero_add, finsupp_sum_apply, Option.some.injEq]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hy]
    exact ht

private noncomputable def expXYW {n A B t : ℕ}
    (idx : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t) : Var n →₀ ℕ :=
  Finsupp.single varX idx.1.val + Finsupp.single varW idx.2.1.val +
    ∑ i : Fin (n + 1), Finsupp.single (varY i) (idx.2.2.val i)

private lemma expXYW_varX {n A B t : ℕ} (idx : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t) :
    expXYW idx varX = idx.1.val := by
  simp [expXYW, varX, varW, varY]

private lemma expXYW_varW {n A B t : ℕ} (idx : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t) :
    expXYW idx varW = idx.2.1.val := by
  simp [expXYW, varX, varW, varY]

private lemma expXYW_varY {n A B t : ℕ} (idx : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t)
    (i : Fin (n + 1)) :
    expXYW idx (varY i) = idx.2.2.val i := by
  simp only [expXYW, Finsupp.add_apply, Finsupp.single_apply, varX, varW, varY,
    reduceCtorEq, ite_false, add_zero, zero_add, finsupp_sum_apply, Sum.inr.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma expXYW_injective {n A B t : ℕ} :
    Function.Injective (@expXYW n A B t) := by
  intro a b h
  have h1 : a.1 = b.1 := Fin.ext (by simpa [expXYW_varX] using DFunLike.congr_fun h varX)
  have h2 : a.2.1 = b.2.1 := Fin.ext (by simpa [expXYW_varW] using DFunLike.congr_fun h varW)
  have h3 : a.2.2 = b.2.2 := Box.ext (funext fun i => by
    simpa [expXYW_varY] using DFunLike.congr_fun h (varY i))
  exact Prod.ext h1 (Prod.ext h2 h3)

private noncomputable def expXY {n E t : ℕ}
    (idx : Fin (E + 1) × Box (n + 1) t) : XYVar n →₀ ℕ :=
  Finsupp.single (none : XYVar n) idx.1.val +
    ∑ i : Fin (n + 1), Finsupp.single (some i) (idx.2.val i)

private lemma expXY_none {n E t : ℕ} (idx : Fin (E + 1) × Box (n + 1) t) :
    expXY idx none = idx.1.val := by
  simp [expXY]

private lemma expXY_some {n E t : ℕ} (idx : Fin (E + 1) × Box (n + 1) t) (i : Fin (n + 1)) :
    expXY idx (some i) = idx.2.val i := by
  simp only [expXY, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add,
    finsupp_sum_apply, Option.some.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma expXY_injective {n E t : ℕ} :
    Function.Injective (@expXY n E t) := by
  intro a b h
  have h1 : a.1 = b.1 := Fin.ext (by simpa [expXY_none] using DFunLike.congr_fun h none)
  have h2 : a.2 = b.2 := Box.ext (funext fun i => by
    simpa [expXY_some] using DFunLike.congr_fun h (some i))
  exact Prod.ext h1 h2

private noncomputable def toPolyXYW (p n A B t : ℕ) [Fact p.Prime] :
    (Fin (A + 1) × Fin (B + 1) × Box (n + 1) t → ZMod p) →ₗ[ZMod p]
      MvPolynomial (Var n) (ZMod p) where
  toFun c := ∑ idx, MvPolynomial.monomial (expXYW idx) (c idx)
  map_add' c₁ c₂ := by simp [Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, MvPolynomial.smul_monomial]

private lemma toPolyXYW_coeff {p n A B t : ℕ} [Fact p.Prime]
    (c : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t → ZMod p)
    (idx : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t) :
    (toPolyXYW p n A B t c).coeff (expXYW idx) = c idx := by
  simp only [toPolyXYW, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    have hne' : expXYW j ≠ expXYW idx := fun h => hne (expXYW_injective h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ idx) h

private lemma toPolyXYW_injective {p n A B t : ℕ} [Fact p.Prime] :
    Function.Injective (toPolyXYW p n A B t) := by
  intro c₁ c₂ h
  funext idx
  simpa [toPolyXYW_coeff] using congrArg (fun q => q.coeff (expXYW idx)) h

private lemma toPolyXYW_support {p n A B t : ℕ} [Fact p.Prime]
    (c : Fin (A + 1) × Fin (B + 1) × Box (n + 1) t → ZMod p)
    {d : Var n →₀ ℕ} (hd : d ∈ (toPolyXYW p n A B t c).support) :
    d varX ≤ A ∧ d varW ≤ B ∧ ∑ i : Fin (n + 1), d (varY i) ≤ t := by
  obtain ⟨idx, _, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have hdeq : d = expXYW idx := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdm)
  subst hdeq
  refine ⟨?_, ?_, ?_⟩
  · rw [expXYW_varX]; exact Nat.lt_succ_iff.mp idx.1.isLt
  · rw [expXYW_varW]; exact Nat.lt_succ_iff.mp idx.2.1.isLt
  · simp_rw [expXYW_varY]; exact idx.2.2.prop

private noncomputable def toPolyXY (p n E t : ℕ) [Fact p.Prime] :
    (Fin (E + 1) × Box (n + 1) t → ZMod p) →ₗ[ZMod p]
      MvPolynomial (XYVar n) (ZMod p) where
  toFun c := ∑ idx, MvPolynomial.monomial (expXY idx) (c idx)
  map_add' c₁ c₂ := by simp [Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, MvPolynomial.smul_monomial]

private noncomputable def fromPolyXY (p n E t : ℕ) [Fact p.Prime] :
    MvPolynomial (XYVar n) (ZMod p) →ₗ[ZMod p]
      (Fin (E + 1) × Box (n + 1) t → ZMod p) where
  toFun Q idx := Q.coeff (expXY idx)
  map_add' Q₁ Q₂ := by funext idx; simp
  map_smul' r Q := by funext idx; simp

private lemma toPolyXY_coeff {p n E t : ℕ} [Fact p.Prime]
    (c : Fin (E + 1) × Box (n + 1) t → ZMod p) (idx : Fin (E + 1) × Box (n + 1) t) :
    (toPolyXY p n E t c).coeff (expXY idx) = c idx := by
  simp only [toPolyXY, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    have hne' : expXY j ≠ expXY idx := fun h => hne (expXY_injective h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ idx) h

private lemma toPolyXY_injective {p n E t : ℕ} [Fact p.Prime] :
    Function.Injective (toPolyXY p n E t) := by
  intro c₁ c₂ h
  funext idx
  simpa [toPolyXY_coeff] using congrArg (fun q => q.coeff (expXY idx)) h

private lemma toPolyXY_support {p n E t : ℕ} [Fact p.Prime]
    (c : Fin (E + 1) × Box (n + 1) t → ZMod p)
    {d : XYVar n →₀ ℕ} (hd : d ∈ (toPolyXY p n E t c).support) :
    InXYBox E t d := by
  obtain ⟨idx, _, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have hdeq : d = expXY idx := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdm)
  subst hdeq
  refine ⟨?_, ?_⟩
  · rw [expXY_none]; exact Nat.lt_succ_iff.mp idx.1.isLt
  · simp_rw [expXY_some]; exact idx.2.prop

private lemma toPolyXY_fromPolyXY {p n E t : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (XYVar n) (ZMod p)) (hQ : ∀ d ∈ Q.support, InXYBox E t d) :
    toPolyXY p n E t (fromPolyXY p n E t Q) = Q := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_cases hd : InXYBox E t d
  · let idx : Fin (E + 1) × Box (n + 1) t :=
      (⟨d none, Nat.lt_succ_of_le hd.1⟩, ⟨fun i => d (some i), hd.2⟩)
    have hidx : expXY idx = d := by
      ext v
      cases v with
      | none => exact expXY_none idx
      | some i => exact expXY_some idx i
    rw [← hidx, toPolyXY_coeff]
    rfl
  · have hQ0 : Q.coeff d = 0 := by
      by_contra hne
      exact hd (hQ d (MvPolynomial.mem_support_iff.mpr hne))
    have hL0 : (toPolyXY p n E t (fromPolyXY p n E t Q)).coeff d = 0 := by
      by_contra hne
      exact hd (toPolyXY_support _ (MvPolynomial.mem_support_iff.mpr hne))
    rw [hL0, hQ0]

private lemma mul_inXYBox {p n h d E' t' : ℕ} [Fact p.Prime]
    (R Q : MvPolynomial (XYVar n) (ZMod p))
    (hR : ∀ m ∈ R.support, InXYBox h d m) (hQ : ∀ m ∈ Q.support, InXYBox E' t' m) :
    ∀ m ∈ (R * Q).support, InXYBox (h + E') (d + t') m := by
  intro m hm
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (MvPolynomial.support_mul R Q hm)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨ha1, ha2⟩ := hR a ha
  obtain ⟨hb1, hb2⟩ := hQ b hb
  constructor
  · change (a + b) none ≤ h + E'
    rw [Finsupp.add_apply]; omega
  · change ∑ i : Fin (n + 1), (a + b) (some i) ≤ d + t'
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]; omega

/-- Linear-algebra existence of a nonzero auxiliary polynomial `Φ` in the `(A, B, t)` box
whose iterates `(δ^j Φ)(X, X, y)` are divisible by `R` for all `0 ≤ j < r`. -/
private lemma exists_aux_poly {p n h d A B t r : ℕ} [Fact p.Prime]
    (R : MvPolynomial (XYVar n) (ZMod p)) (hR : R ≠ 0)
    (hRbox : ∀ m ∈ R.support, InXYBox h d m)
    (hh : h ≤ A + B + r) (hd : d ≤ t)
    (hdim : r * ((A + B + r + 1) * (t + (n + 1)).choose (n + 1) -
        (A + B + r - h + 1) * (t - d + (n + 1)).choose (n + 1)) <
      (A + 1) * (B + 1) * (t + (n + 1)).choose (n + 1)) :
    ∃ Φ : MvPolynomial (Var n) (ZMod p), Φ ≠ 0 ∧
      (∀ m ∈ Φ.support, m varX ≤ A ∧ m varW ≤ B ∧ ∑ i : Fin (n + 1), m (varY i) ≤ t) ∧
      ∀ j < r, R ∣ collapseW p n (delta^[j] Φ) := by
  classical
  set E := A + B + r
  let V := Fin (A + 1) × Fin (B + 1) × Box (n + 1) t → ZMod p
  let W := Fin (E + 1) × Box (n + 1) t → ZMod p
  let U := Fin (E - h + 1) × Box (n + 1) (t - d) → ZMod p
  let mulR : U →ₗ[ZMod p] W :=
    (fromPolyXY p n E t).comp ((LinearMap.mulLeft (ZMod p) R).comp (toPolyXY p n (E - h) (t - d)))
  have hmulR_box (u : U) : ∀ m ∈ (R * toPolyXY p n (E - h) (t - d) u).support, InXYBox E t m := by
    intro m hm
    have h1 := mul_inXYBox R (toPolyXY p n (E - h) (t - d) u) hRbox
      (fun _ h => toPolyXY_support u h) m hm
    exact ⟨by have := h1.1; omega, by have := h1.2; omega⟩
  have hmulR_inj : Function.Injective mulR := by
    intro u₁ u₂ heq
    have h1 : toPolyXY p n E t (mulR u₁) = toPolyXY p n E t (mulR u₂) := congrArg _ heq
    dsimp [mulR] at h1
    rw [toPolyXY_fromPolyXY _ (hmulR_box u₁), toPolyXY_fromPolyXY _ (hmulR_box u₂)] at h1
    exact toPolyXY_injective (mul_left_cancel₀ hR h1)
  let Rsub : Submodule (ZMod p) W := LinearMap.range mulR
  have hfin_V : Module.finrank (ZMod p) V =
      (A + 1) * (B + 1) * (t + (n + 1)).choose (n + 1) := by
    simp [V, Fintype.card_prod, card_box, mul_assoc]
  have hfin_W : Module.finrank (ZMod p) W = (E + 1) * (t + (n + 1)).choose (n + 1) := by
    simp [W, Fintype.card_prod, card_box]
  have hfin_Rsub : Module.finrank (ZMod p) Rsub =
      (E - h + 1) * (t - d + (n + 1)).choose (n + 1) := by
    rw [LinearMap.finrank_range_of_inj hmulR_inj]
    simp [U, Fintype.card_prod, card_box]
  have hfin_Q : Module.finrank (ZMod p) (W ⧸ Rsub) =
      (E + 1) * (t + (n + 1)).choose (n + 1) -
      (E - h + 1) * (t - d + (n + 1)).choose (n + 1) := by
    have hadd := Submodule.finrank_quotient_add_finrank Rsub
    omega
  let step (j : Fin r) : V →ₗ[ZMod p] W ⧸ Rsub :=
    Rsub.mkQ.comp ((fromPolyXY p n E t).comp
      ((collapseW p n).toLinearMap.comp
        ((deltaLin p n ^ j.val).comp (toPolyXYW p n A B t))))
  let L : V →ₗ[ZMod p] (Fin r → W ⧸ Rsub) := LinearMap.pi step
  have hfin_target : Module.finrank (ZMod p) (Fin r → W ⧸ Rsub) < Module.finrank (ZMod p) V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfin_Q, hfin_V]
    exact hdim
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    rw [hbot, finrank_bot, add_zero] at hrk
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨toPolyXYW p n A B t c, ?_, fun m hm => toPolyXYW_support c hm, ?_⟩
  · intro h0
    exact hc_ne (toPolyXYW_injective (h0.trans (map_zero _).symm))
  · intro j hj
    have hiter : (deltaLin p n ^ j) (toPolyXYW p n A B t c) =
        delta^[j] (toPolyXYW p n A B t c) := by
      clear hj hc_ker hfin_target
      induction j with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
        rfl
    have hmem : fromPolyXY p n E t (collapseW p n (delta^[j] (toPolyXYW p n A B t c))) ∈ Rsub := by
      have h0 : L c ⟨j, hj⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨j, hj⟩
      dsimp [L, step] at h0
      rw [hiter] at h0
      exact (Submodule.Quotient.mk_eq_zero Rsub).mp h0
    obtain ⟨u, hu⟩ := hmem
    have hbox_lhs : ∀ m ∈ (collapseW p n (delta^[j] (toPolyXYW p n A B t c))).support,
        InXYBox E t m := by
      have h0 : ∀ m ∈ (toPolyXYW p n A B t c).support, InTotalXW (A + B) t m := by
        intro m hm
        obtain ⟨h1, h2, h3⟩ := toPolyXYW_support c hm
        exact ⟨by omega, h3⟩
      have h1 := collapseW_inXYBox _ (delta_iter_inTotalXW j _ h0)
      intro m hm
      obtain ⟨ha, hb⟩ := h1 m hm
      exact ⟨by omega, hb⟩
    have heq := congrArg (toPolyXY p n E t) hu.symm
    rw [toPolyXY_fromPolyXY _ hbox_lhs] at heq
    dsimp [mulR] at heq
    rw [toPolyXY_fromPolyXY _ (hmulR_box u)] at heq
    exact ⟨toPolyXY p n (E - h) (t - d) u, heq⟩

/-- Extract the coefficient of `W^w` in `Φ(X, W, y)` as an element of
`MvPolynomial (Fin (n + 1)) (Polynomial (ZMod p))`. -/
private noncomputable def sliceW {p n : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p)) (w : ℕ) :
    MvPolynomial (Fin (n + 1)) (Polynomial (ZMod p)) :=
  ∑ m ∈ Φ.support.filter (fun m => m varW = w),
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) => m (varY i))
      (Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m varX))

private lemma evalPolylog_eq_sum_sliceW {p n B : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hB : ∀ m ∈ Φ.support, m varW ≤ B) :
    evalPolylog p n Φ =
      ∑ w ∈ Finset.range (B + 1),
        Polynomial.X ^ (w * p) *
          MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w) := by
  classical
  have hlhs : evalPolylog p n Φ =
      ∑ m ∈ Φ.support,
        Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m varX) *
          Polynomial.X ^ (m varW * p) *
          ∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i) := by
    conv_lhs => rw [Φ.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : evalPolylog p n (MvPolynomial.C (Φ.coeff m)) = Polynomial.C (Φ.coeff m) := by
      simp [evalPolylog]
    rw [hC, map_finsuppProd]
    simp only [map_pow]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
      Fin.prod_univ_two]
    simp only [evalPolylog, MvPolynomial.aeval_X, ← pow_mul, mul_comm p, varX, varW, varY]
    ring
  rw [hlhs]
  have hrhs : ∀ w ∈ Finset.range (B + 1),
      Polynomial.X ^ (w * p) *
        MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w) =
      ∑ m ∈ Φ.support.filter (fun m => m varW = w),
        Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m varX) *
          Polynomial.X ^ (m varW * p) *
          ∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i) := by
    intro w _
    simp only [sliceW, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmw : m varW = w := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hmw]
    change Polynomial.X ^ (w * p) * (Polynomial.C (Φ.coeff m) * Polynomial.X ^ m varX *
      ∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i)) = _
    ring
  rw [Finset.sum_congr rfl hrhs]
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB m hm))) _

private lemma sliceW_deg_bounds {p n A t : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hΦ : ∀ m ∈ Φ.support, m varX ≤ A ∧ ∑ i : Fin (n + 1), m (varY i) ≤ t) (w : ℕ) :
    (∀ d, ((sliceW Φ w).coeff d).natDegree ≤ A) ∧ (sliceW Φ w).totalDegree ≤ t := by
  classical
  constructor
  · intro d
    simp only [sliceW, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have hA := (hΦ m (Finset.mem_filter.mp hm).1).1
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hA
    · simp
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun d hd => ?_
    obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have hdeq : d = Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) => m (varY i) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdm)
    subst hdeq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (hΦ m (Finset.mem_filter.mp hm).1).2

private lemma exists_sliceW_ne_zero {p n B : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p)) (hΦ : Φ ≠ 0)
    (hB : ∀ m ∈ Φ.support, m varW ≤ B) :
    ∃ w ≤ B, sliceW Φ w ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hΦ
  refine ⟨m₀ varW, hB m₀ hm₀, ?_⟩
  intro hzero
  let d₀ : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i : Fin (n + 1) => m₀ (varY i)
  have hcoeff := congrArg (fun q => Polynomial.lcoeff (ZMod p) (m₀ varX) (q.coeff d₀)) hzero
  simp only [sliceW, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_sum, map_zero,
    Polynomial.lcoeff_apply] at hcoeff
  have hsingle :
      ∑ m ∈ Φ.support.filter (fun m => m varW = m₀ varW),
        (if (Finsupp.equivFunOnFinite.symm fun i => m (varY i)) = d₀ then
          Polynomial.C (Φ.coeff m) * Polynomial.X ^ m varX else 0).coeff (m₀ varX) =
      Φ.coeff m₀ := by
    rw [Finset.sum_eq_single m₀]
    · simp [d₀]
    · intro m hm hne
      split_ifs with heq
      · rw [Polynomial.coeff_C_mul_X_pow]
        have hmx : m varX ≠ m₀ varX := by
          intro hx
          apply hne
          ext v
          rcases v with i | j
          · fin_cases i
            · exact hx
            · exact (Finset.mem_filter.mp hm).2
          · change m (varY j) = m₀ (varY j)
            simpa [d₀] using DFunLike.congr_fun heq j
        exact ite_eq_right hmx.symm
      · simp
    · intro h
      have hmem : m₀ ∈ Φ.support.filter (fun m => m varW = m₀ varW) :=
        Finset.mem_filter.mpr ⟨hm₀, rfl⟩
      exact absurd hmem h
  rw [hsingle] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff

private lemma evalPolylog_ne_zero {p n A B t : ℕ} [Fact p.Prime]
    (ht : t < p)
    (hH : (t + (n + 1)).choose (n + 1) * A + ((t + (n + 1)).choose (n + 1)).choose 2 < p)
    (Φ : MvPolynomial (Var n) (ZMod p)) (hΦ : Φ ≠ 0)
    (hΦbox : ∀ m ∈ Φ.support, m varX ≤ A ∧ m varW ≤ B ∧ ∑ i : Fin (n + 1), m (varY i) ≤ t) :
    evalPolylog p n Φ ≠ 0 := by
  classical
  have hex : ∃ w, sliceW Φ w ≠ 0 := by
    obtain ⟨w, _, hw⟩ := exists_sliceW_ne_zero Φ hΦ (fun m hm => (hΦbox m hm).2.1)
    exact ⟨w, hw⟩
  let w₀ := Nat.find hex
  have hw₀_ne : sliceW Φ w₀ ≠ 0 := Nat.find_spec hex
  have hw₀_min : ∀ w < w₀, sliceW Φ w = 0 := fun w hw => not_not.mp (Nat.find_min hex hw)
  have hw₀_le : w₀ ≤ B := by
    obtain ⟨w, hwB, hw⟩ := exists_sliceW_ne_zero Φ hΦ (fun m hm => (hΦbox m hm).2.1)
    exact (Nat.find_min' hex hw).trans hwB
  obtain ⟨hdegA, hdegt⟩ :=
    sliceW_deg_bounds Φ (fun m hm => ⟨(hΦbox m hm).1, (hΦbox m hm).2.2⟩) w₀
  have hnotdvd : ¬ Polynomial.X ^ p ∣
      MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w₀) :=
    polylog_box_not_dvd_X_pow_p p n t A ht hH (sliceW Φ w₀) hw₀_ne hdegA hdegt
  intro hF0
  apply hnotdvd
  have hsum := evalPolylog_eq_sum_sliceW Φ (fun m hm => (hΦbox m hm).2.1)
  rw [hF0] at hsum
  have hmem : w₀ ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hw₀_le)
  have hsplit :
      Polynomial.X ^ (w₀ * p) *
        MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w₀) =
      -(∑ w ∈ (Finset.range (B + 1)).erase w₀,
        Polynomial.X ^ (w * p) *
          MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w)) := by
    rw [← Finset.add_sum_erase _ _ hmem] at hsum
    exact eq_neg_of_add_eq_zero_left hsum.symm
  have hdvd_rest :
      Polynomial.X ^ ((w₀ + 1) * p) ∣
        ∑ w ∈ (Finset.range (B + 1)).erase w₀,
          Polynomial.X ^ (w * p) *
            MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w) := by
    refine Finset.dvd_sum fun w hw => ?_
    have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    by_cases hlt : w < w₀
    · rw [hw₀_min w hlt, map_zero, mul_zero]; exact dvd_zero _
    · have hge : w₀ + 1 ≤ w := by omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (Nat.mul_le_mul_right p hge)) _
  have hdvd_term :
      Polynomial.X ^ ((w₀ + 1) * p) ∣
        Polynomial.X ^ (w₀ * p) *
          MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) (sliceW Φ w₀) := by
    rw [hsplit]
    exact dvd_neg.mpr hdvd_rest
  rw [Nat.add_mul, one_mul, pow_add] at hdvd_term
  exact (mul_dvd_mul_iff_left (pow_ne_zero (w₀ * p) Polynomial.X_ne_zero)).mp hdvd_term

private lemma natDegree_finiteLi_le (p k : ℕ) [Fact p.Prime] :
    (finiteLi p k).natDegree ≤ p - 1 := by
  unfold finiteLi
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjp : j < p - 1 := Finset.mem_range.mp hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma natDegree_evalPolylog_le {p n A B t : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial (Var n) (ZMod p))
    (hΦbox : ∀ m ∈ Φ.support, m varX ≤ A ∧ m varW ≤ B ∧ ∑ i : Fin (n + 1), m (varY i) ≤ t) :
    (evalPolylog p n Φ).natDegree ≤ A + p * B + (p - 1) * t := by
  classical
  have hlhs : evalPolylog p n Φ =
      ∑ m ∈ Φ.support,
        Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m varX) *
          Polynomial.X ^ (m varW * p) *
          ∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i) := by
    conv_lhs => rw [Φ.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : evalPolylog p n (MvPolynomial.C (Φ.coeff m)) = Polynomial.C (Φ.coeff m) := by
      simp [evalPolylog]
    rw [hC, map_finsuppProd]
    simp only [map_pow]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
      Fin.prod_univ_two]
    simp only [evalPolylog, MvPolynomial.aeval_X, ← pow_mul, mul_comm p, varX, varW, varY]
    ring
  rw [hlhs]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  obtain ⟨hA, hB, ht⟩ := hΦbox m hm
  have hprod : (∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i)).natDegree ≤
      (p - 1) * t := by
    calc
      (∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ m (varY i)).natDegree
          ≤ ∑ i : Fin (n + 1), (finiteLi p (i.val + 1) ^ m (varY i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i : Fin (n + 1), m (varY i) * (p - 1) :=
        Finset.sum_le_sum fun i _ =>
          (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_finiteLi_le p _))
      _ = (∑ i : Fin (n + 1), m (varY i)) * (p - 1) := (Finset.sum_mul ..).symm
      _ ≤ t * (p - 1) := Nat.mul_le_mul_right _ ht
      _ = (p - 1) * t := Nat.mul_comm _ _
  have h1 : (Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m varX) *
      Polynomial.X ^ (m varW * p)).natDegree ≤ A + p * B := by
    rw [mul_assoc, ← pow_add]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have : m varW * p ≤ p * B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p hB
    omega
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 hprod)

private lemma DPoly_preserves_pow_dvd {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∀ k m (Q : Polynomial (ZMod p)),
      k ≤ m → (Polynomial.X - Polynomial.C a) ^ (m - k) ∣
        DPoly^[k] ((Polynomial.X - Polynomial.C a) ^ m * Q) := by
  intro k
  induction k with
  | zero =>
    intro m Q _
    simp
  | succ k ih =>
    intro m Q hkm
    have hm1 : 1 ≤ m := by omega
    rw [Function.iterate_succ_apply]
    have hstep :
        DPoly ((Polynomial.X - Polynomial.C a) ^ m * Q) =
        (Polynomial.X - Polynomial.C a) ^ (m - 1) *
          (Polynomial.C (m : ZMod p) * Polynomial.X * (1 - Polynomial.X) * Q +
            (Polynomial.X - Polynomial.C a) * DPoly Q) := by
      rw [DPoly_mul]
      have hpow : DPoly ((Polynomial.X - Polynomial.C a) ^ m) =
          Polynomial.X * (1 - Polynomial.X) *
            (Polynomial.C (m : ZMod p) * (Polynomial.X - Polynomial.C a) ^ (m - 1)) := by
        simp [DPoly, Polynomial.derivative_pow]
      rw [hpow]
      have hsplit : (Polynomial.X - Polynomial.C a) ^ m =
          (Polynomial.X - Polynomial.C a) ^ (m - 1) * (Polynomial.X - Polynomial.C a) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      conv_lhs => rw [hsplit]
      ring
    rw [hstep]
    have heq : m - (k + 1) = (m - 1) - k := by omega
    rw [heq]
    exact ih (m - 1) _ (by omega)

private lemma DPoly_iter_eval_lead {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∀ m (Q : Polynomial (ZMod p)),
      (DPoly^[m] ((Polynomial.X - Polynomial.C a) ^ m * Q)).eval a =
        (m.factorial : ZMod p) * (a * (1 - a)) ^ m * Q.eval a := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro Q
    rw [Function.iterate_succ_apply]
    have hstep :
        DPoly ((Polynomial.X - Polynomial.C a) ^ (m + 1) * Q) =
        (Polynomial.X - Polynomial.C a) ^ m *
          (Polynomial.C ((m + 1 : ℕ) : ZMod p) * Polynomial.X * (1 - Polynomial.X) * Q) +
        (Polynomial.X - Polynomial.C a) ^ (m + 1) * DPoly Q := by
      rw [DPoly_mul]
      have hpow : DPoly ((Polynomial.X - Polynomial.C a) ^ (m + 1)) =
          Polynomial.X * (1 - Polynomial.X) *
            (Polynomial.C ((m + 1 : ℕ) : ZMod p) * (Polynomial.X - Polynomial.C a) ^ m) := by
        simp [DPoly, Polynomial.derivative_pow]
      rw [hpow]
      ring
    have hD_add (k : ℕ) (F G : Polynomial (ZMod p)) :
        DPoly^[k] (F + G) = DPoly^[k] F + DPoly^[k] G := by
      induction k generalizing F G with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, DPoly_add, ihk]
    rw [hstep, hD_add, Polynomial.eval_add, ih]
    have hdvd : (Polynomial.X - Polynomial.C a) ^ 1 ∣
        DPoly^[m] ((Polynomial.X - Polynomial.C a) ^ (m + 1) * DPoly Q) := by
      simpa using DPoly_preserves_pow_dvd a m (m + 1) (DPoly Q) (Nat.le_succ m)
    obtain ⟨U, hU⟩ := hdvd
    have hzero : (DPoly^[m] ((Polynomial.X - Polynomial.C a) ^ (m + 1) * DPoly Q)).eval a = 0 := by
      rw [hU]; simp
    rw [hzero, add_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma pow_dvd_of_DPoly_eval_zero {p : ℕ} [Fact p.Prime]
    (a : ZMod p) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (F : Polynomial (ZMod p)) :
    ∀ m ≤ p, (∀ j < m, (DPoly^[j] F).eval a = 0) →
      (Polynomial.X - Polynomial.C a) ^ m ∣ F := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro hmp hzero
    obtain ⟨Q, hQ⟩ := ih (by omega) (fun j hj => hzero j (by omega))
    have hm_zero : (DPoly^[m] F).eval a = 0 := hzero m (Nat.lt_succ_self m)
    rw [hQ, DPoly_iter_eval_lead] at hm_zero
    have hfac_ne : (m.factorial : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hle : p ≤ m := by
        have hp : Nat.Prime p := Fact.out
        clear h0 hm_zero hQ hzero ih hmp
        induction m with
        | zero =>
          have := Nat.le_of_dvd Nat.one_pos hdvd
          have := hp.two_le
          omega
        | succ k ihk =>
          rw [Nat.factorial_succ] at hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos k) h1
          · exact (ihk h2).trans (Nat.le_succ k)
      omega
    have ha1' : (1 : ZMod p) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
    have hbase_ne : (a * (1 - a)) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero ha0 ha1')
    have hQ0 : Q.eval a = 0 := (mul_eq_zero.mp hm_zero).resolve_left (mul_ne_zero hfac_ne hbase_ne)
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
    refine ⟨Q', ?_⟩
    rw [hQ, hQ', pow_succ]
    ring

private lemma prod_pow_dvd_of_forall_pow_dvd {K : Type*} [Field K]
    (S : Finset K) (r : ℕ) (F : Polynomial K)
    (h : ∀ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r ∣ F) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r) ∣ F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hd1 : (Polynomial.X - Polynomial.C a) ^ r ∣ F := h a (Finset.mem_insert_self a s)
    have hd2 : (∏ b ∈ s, (Polynomial.X - Polynomial.C b) ^ r) ∣ F :=
      ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ r)
        (∏ b ∈ s, (Polynomial.X - Polynomial.C b) ^ r) := by
      refine IsCoprime.prod_right fun b hb => ?_
      have hab : a ≠ b := fun heq => ha (heq ▸ hb)
      have hlin : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
        refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C (-(b - a)⁻¹), ?_⟩
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        calc
          Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
              Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
            Polynomial.C ((b - a)⁻¹ * (b - a)) := by simp only [map_mul, map_sub, map_neg]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
      exact (hlin.pow_left).pow_right
    exact hcop.mul_dvd hd1 hd2

/-- **Parametric Lemma 3.1 (`lem:mixed-disc-count`)**: given a nonzero relation
`R(X, y_1, …, y_{n+1}) ∈ 𝔽_p[X, y_1, …, y_{n+1}]` of `X`-degree at most `h` and total
`y`-degree at most `d`, and any box parameters `(A, B, t, r)` satisfying the dimension
inequality and Corollary 2.1's nonvanishing threshold, the root set
`S = {a ∈ 𝔽_p \ {0, 1} : R(a, ℓ(a)) = 0}` satisfies `S.card * r ≤ A + p * B + (p - 1) * t`. -/
theorem mixed_disc_count_of_params (p n h d A B t r : ℕ) [Fact p.Prime]
    (R : MvPolynomial (XYVar n) (ZMod p)) (hR : R ≠ 0)
    (hRbox : ∀ m ∈ R.support, m none ≤ h ∧ ∑ i : Fin (n + 1), m (some i) ≤ d)
    (ht : t < p) (hr : r ≤ p)
    (hh : h ≤ A + B + r) (hd : d ≤ t)
    (hH : (t + (n + 1)).choose (n + 1) * A + ((t + (n + 1)).choose (n + 1)).choose 2 < p)
    (hdim : r * ((A + B + r + 1) * (t + (n + 1)).choose (n + 1) -
        (A + B + r - h + 1) * (t - d + (n + 1)).choose (n + 1)) <
      (A + 1) * (B + 1) * (t + (n + 1)).choose (n + 1)) :
    (Finset.univ.filter fun a : ZMod p =>
        a ≠ 0 ∧ a ≠ 1 ∧ evalAt p n a R = 0).card * r ≤
      A + p * B + (p - 1) * t := by
  classical
  obtain ⟨Φ, hΦ_ne, hΦbox, hΦdiv⟩ := exists_aux_poly R hR hRbox hh hd hdim
  set F := evalPolylog p n Φ
  have hF_ne : F ≠ 0 := evalPolylog_ne_zero ht hH Φ hΦ_ne hΦbox
  have hF_deg : F.natDegree ≤ A + p * B + (p - 1) * t := natDegree_evalPolylog_le Φ hΦbox
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a ≠ 1 ∧ evalAt p n a R = 0
  have hdvd_each : ∀ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r ∣ F := by
    intro a ha
    obtain ⟨_, ha0, ha1, haR⟩ := Finset.mem_filter.mp ha
    refine pow_dvd_of_DPoly_eval_zero a ha0 ha1 F r hr fun j hj => ?_
    obtain ⟨Q, hQ⟩ := hΦdiv j hj
    rw [← evalPolylog_delta_iter, eval_evalPolylog_eq_evalAt_collapseW, hQ, map_mul, haR,
      zero_mul]
  have hdvd_prod : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r) ∣ F :=
    prod_pow_dvd_of_forall_pow_dvd S r F hdvd_each
  have hprod_deg : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r).natDegree = S.card * r := by
    have hmonic : ∀ a ∈ S, ((Polynomial.X - Polynomial.C a) ^ r).Monic := fun a _ =>
      (Polynomial.monic_X_sub_C a).pow r
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    have hdeg_each : ∀ a ∈ S, ((Polynomial.X - Polynomial.C a) ^ r).natDegree = r := fun a _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hdeg_each, Finset.sum_const, smul_eq_mul]
  calc
    S.card * r = (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ r).natDegree := hprod_deg.symm
    _ ≤ F.natDegree := Polynomial.natDegree_le_of_dvd hdvd_prod hF_ne
    _ ≤ A + p * B + (p - 1) * t := hF_deg

private lemma choose_sub_choose_le (m t d : ℕ) (hd : d ≤ t) :
    ((t + m).choose m - (t - d + m).choose m) * (t + 1) ≤ d * m * (t + m).choose m := by
  cases m with
  | zero => simp
  | succ m' =>
    have hstep : ∀ k, (k + 1 + (m' + 1)).choose (m' + 1) - (k + (m' + 1)).choose (m' + 1) ≤
        (k + (m' + 1)).choose m' := by
      intro k
      have h1 : k + 1 + (m' + 1) = (k + (m' + 1)) + 1 := by omega
      rw [h1, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      omega
    have htele : ∀ j ≤ t, (t + (m' + 1)).choose (m' + 1) - (t - j + (m' + 1)).choose (m' + 1) ≤
        j * (t + m').choose m' := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : (t - j + (m' + 1)).choose (m' + 1) - (t - (j + 1) + (m' + 1)).choose (m' + 1) ≤
            (t - (j + 1) + (m' + 1)).choose m' := by
          have heq : t - j = (t - (j + 1)) + 1 := by omega
          rw [heq]
          exact hstep (t - (j + 1))
        have hmono : (t - (j + 1) + (m' + 1)).choose m' ≤ (t + m').choose m' :=
          Nat.choose_le_choose m' (by omega)
        have hle2 : (t - (j + 1) + (m' + 1)).choose (m' + 1) ≤ (t - j + (m' + 1)).choose (m' + 1) :=
          Nat.choose_le_choose (m' + 1) (by omega)
        have hle1 : (t - j + (m' + 1)).choose (m' + 1) ≤ (t + (m' + 1)).choose (m' + 1) :=
          Nat.choose_le_choose (m' + 1) (by omega)
        rw [Nat.succ_mul]
        omega
    have hkey := htele d hd
    have hmul : (t + m').choose m' * (t + 1) ≤ (m' + 1) * (t + (m' + 1)).choose (m' + 1) := by
      have hid : (t + m' + 1) * (t + m').choose m' = (t + m' + 1).choose (m' + 1) * (m' + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m' ≤ t + m' by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m' + 1 ≤ t + m' + 1 by omega)
        have hsub1 : t + m' - m' = t := by omega
        have hsub2 : t + m' + 1 - (m' + 1) = t := by omega
        rw [hsub1] at h1
        rw [hsub2] at h2
        have hpos : 0 < m'.factorial * t.factorial :=
          Nat.mul_pos (Nat.factorial_pos m') (Nat.factorial_pos t)
        have hmul_eq :
            ((t + m' + 1) * (t + m').choose m') * (m'.factorial * t.factorial) =
            ((t + m' + 1).choose (m' + 1) * (m' + 1)) * (m'.factorial * t.factorial) := by
          calc
            _ = (t + m' + 1) * ((t + m').choose m' * m'.factorial * t.factorial) := by ring
            _ = (t + m' + 1) * (t + m').factorial := by rw [h1]
            _ = (t + m' + 1).factorial := (Nat.factorial_succ (t + m')).symm
            _ = (t + m' + 1).choose (m' + 1) * (m' + 1).factorial * t.factorial := h2.symm
            _ = (t + m' + 1).choose (m' + 1) * ((m' + 1) * m'.factorial) * t.factorial := by
              rw [Nat.factorial_succ]
            _ = ((t + m' + 1).choose (m' + 1) * (m' + 1)) * (m'.factorial * t.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq
      have hle : (t + m').choose m' * (t + 1) ≤ (t + m').choose m' * (t + m' + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc
        (t + m').choose m' * (t + 1) ≤ (t + m').choose m' * (t + m' + 1) := hle
        _ = (t + m' + 1).choose (m' + 1) * (m' + 1) := by rw [Nat.mul_comm, hid]
        _ = (m' + 1) * (t + (m' + 1)).choose (m' + 1) := by
          rw [Nat.mul_comm, Nat.add_assoc]
    calc
      ((t + (m' + 1)).choose (m' + 1) - (t - d + (m' + 1)).choose (m' + 1)) * (t + 1)
          ≤ (d * (t + m').choose m') * (t + 1) := Nat.mul_le_mul_right _ hkey
      _ = d * ((t + m').choose m' * (t + 1)) := by ring
      _ ≤ d * ((m' + 1) * (t + (m' + 1)).choose (m' + 1)) := Nat.mul_le_mul_left _ hmul
      _ = d * (m' + 1) * (t + (m' + 1)).choose (m' + 1) := by ring

/-- **Explicit parameter instantiation of Lemma 3.1**: with `A = r = t^2` and
`B = b * t` where `b = 3 * (n + 1) * d + h + 2`, whenever `t ≥ max d b`, `t^2 < p`, and
`N_t * t^2 + C(N_t, 2) < p`, we have `S.card * t ≤ t + (b + 1) * p`. -/
theorem mixed_disc_count_explicit (p n h d t : ℕ) [Fact p.Prime]
    (R : MvPolynomial (XYVar n) (ZMod p)) (hR : R ≠ 0)
    (hRbox : ∀ m ∈ R.support, m none ≤ h ∧ ∑ i : Fin (n + 1), m (some i) ≤ d)
    (ht_pos : 0 < t)
    (hd : d ≤ t)
    (hb_le : 3 * (n + 1) * d + h + 2 ≤ t)
    (ht2_lt : t ^ 2 < p)
    (hH : (t + (n + 1)).choose (n + 1) * t ^ 2 +
        ((t + (n + 1)).choose (n + 1)).choose 2 < p) :
    (Finset.univ.filter fun a : ZMod p =>
        a ≠ 0 ∧ a ≠ 1 ∧ evalAt p n a R = 0).card * t ≤
      t + (3 * (n + 1) * d + h + 3) * p := by
  set b := 3 * (n + 1) * d + h + 2
  set A := t ^ 2
  set r := t ^ 2
  set B := b * t
  set E := A + B + r
  set Nt := (t + (n + 1)).choose (n + 1)
  set Ntd := (t - d + (n + 1)).choose (n + 1)
  have ht_lt : t < p := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) t) ht2_lt
  have hE_le : E + 1 ≤ 3 * t * (t + 1) := by
    have : B ≤ t * t := Nat.mul_le_mul_right t hb_le
    dsimp [E, A, r]
    nlinarith
  have hNtd_le : Ntd ≤ Nt := Nat.choose_le_choose (n + 1) (by omega)
  have hNt_pos : 0 < Nt := Nat.choose_pos (by omega)
  have hh_le : h ≤ E := by
    have : h ≤ b := by omega
    have : b ≤ B := Nat.le_mul_of_pos_right b ht_pos
    omega
  have hcodim :
      (E + 1) * Nt - (E - h + 1) * Ntd = (E + 1) * (Nt - Ntd) + h * Ntd := by
    have hmul_le : (E - h + 1) * Ntd ≤ (E + 1) * Nt :=
      Nat.mul_le_mul (by omega) hNtd_le
    zify [hmul_le, hNtd_le, hh_le]
    ring
  have hdiff_mul := choose_sub_choose_le (n + 1) t d hd
  have hdim_inner : ((E + 1) * (Nt - Ntd) + h * Ntd) * (t + 1) < (t + 1) * (B + 1) * Nt := by
    have h1 : (E + 1) * (Nt - Ntd) * (t + 1) ≤ 3 * t * (t + 1) * (d * (n + 1) * Nt) := by
      calc
        (E + 1) * (Nt - Ntd) * (t + 1) = (E + 1) * ((Nt - Ntd) * (t + 1)) := by ring
        _ ≤ (3 * t * (t + 1)) * (d * (n + 1) * Nt) := Nat.mul_le_mul hE_le hdiff_mul
    have h2 : h * Ntd * (t + 1) ≤ h * Nt * (t + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNtd_le)
    have h3 : 3 * t * (t + 1) * (d * (n + 1) * Nt) + h * Nt * (t + 1) <
        (t + 1) * (b * t + 1) * Nt := by
      have hcoef : 3 * (n + 1) * d * t + h < b * t + 1 := by
        dsimp [b]
        nlinarith
      have hmul := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left hcoef (Nat.succ_pos t)) hNt_pos
      linarith
    dsimp [B]
    linarith
  have hdim_codim : (E + 1) * Nt - (E - h + 1) * Ntd < (B + 1) * Nt := by
    rw [hcodim]
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul_right (t + 1) hge
    nlinarith
  have hdim : r * ((E + 1) * Nt - (E - h + 1) * Ntd) < (A + 1) * (B + 1) * Nt := by
    have hr_le : r < A + 1 := by omega
    calc
      r * ((E + 1) * Nt - (E - h + 1) * Ntd) ≤ r * ((B + 1) * Nt) :=
        Nat.mul_le_mul_left r (le_of_lt hdim_codim)
      _ < (A + 1) * ((B + 1) * Nt) :=
        Nat.mul_lt_mul_of_pos_right hr_le (Nat.mul_pos (Nat.succ_pos B) hNt_pos)
      _ = (A + 1) * (B + 1) * Nt := by ring
  have hmain := mixed_disc_count_of_params p n h d A B t r R hR hRbox ht_lt (le_of_lt ht2_lt)
    hh_le hd hH hdim
  have hrhs : A + p * B + (p - 1) * t ≤ (t + (b + 1) * p) * t := by
    dsimp [A, B]
    have hp1 : p - 1 ≤ p := Nat.sub_le p 1
    nlinarith
  have htot :
      (Finset.univ.filter fun a : ZMod p =>
          a ≠ 0 ∧ a ≠ 1 ∧ evalAt p n a R = 0).card * t * t ≤
        (t + (b + 1) * p) * t := by
    calc
      _ = (Finset.univ.filter fun a : ZMod p =>
            a ≠ 0 ∧ a ≠ 1 ∧ evalAt p n a R = 0).card * r := by dsimp [r]; ring
      _ ≤ A + p * B + (p - 1) * t := hmain
      _ ≤ (t + (b + 1) * p) * t := hrhs
  exact Nat.le_of_mul_le_mul_right htot ht_pos

end ChabautyKimDiscs.MixedDiscCount
