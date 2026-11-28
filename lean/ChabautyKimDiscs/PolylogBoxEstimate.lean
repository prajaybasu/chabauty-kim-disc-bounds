module

public import ChabautyKimDiscs.LogarithmicZeroEstimate
public import ChabautyKimDiscs.PolylogZeroEstimate
import Mathlib.Tactic

/-!
# Box zero estimate for classical finite polylogarithms (Corollary 2.1)

This file derives Corollary 2.1 of the paper directly from
`LogarithmicZeroEstimate.cyclic_logarithmic_zero_estimate` and the differential
identities and kernel theorem in `PolylogZeroEstimate`.
-/

public section

namespace ChabautyKimDiscs.PolylogBoxEstimate

open Polynomial Matrix ChabautyKimDiscs.LogarithmicZeroEstimate
  ChabautyKimDiscs.PolylogZeroEstimate

/-- Exponent tuples of total degree at most `t` in `m` variables. -/
@[ext]
structure Box (m t : ℕ) where
  /-- Exponent tuple `Fin m → ℕ`. -/
  val : Fin m → ℕ
  /-- Total degree bound `∑ i, val i ≤ t`. -/
  prop : ∑ i, val i ≤ t

@[expose] def boxFinset (m t : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (t + 1)).filter fun f => ∑ i, f i ≤ t

lemma mem_boxFinset {m t : ℕ} {f : Fin m → ℕ} :
    f ∈ boxFinset m t ↔ ∑ i, f i ≤ t := by
  simp only [boxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

@[expose] def boxEquivFinset (m t : ℕ) : Box m t ≃ { f : Fin m → ℕ // f ∈ boxFinset m t } where
  toFun e := ⟨e.val, mem_boxFinset.mpr e.prop⟩
  invFun e := ⟨e.val, mem_boxFinset.mp e.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance boxFintype (m t : ℕ) : Fintype (Box m t) :=
  Fintype.ofEquiv { f : Fin m → ℕ // f ∈ boxFinset m t } (boxEquivFinset m t).symm

/-- The number of monomials in `m` variables of total degree at most `t` is `C(t + m, m)`. -/
theorem card_box (m t : ℕ) : Fintype.card (Box m t) = (t + m).choose m := by
  induction m generalizing t with
  | zero =>
    have : Unique (Box 0 t) :=
      ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x => Box.ext (funext fun i => Fin.elim0 i)⟩
    simp [Fintype.card_unique]
  | succ m ihm =>
    induction t with
    | zero =>
      have : Unique (Box (m + 1) 0) :=
        ⟨⟨⟨fun _ => 0, by simp⟩⟩, fun x => Box.ext (funext fun i => by
          have h := x.prop
          rw [Nat.le_zero, Finset.sum_eq_zero_iff] at h
          exact h i (Finset.mem_univ i))⟩
      simp [Fintype.card_unique]
    | succ t iht =>
      let e : Box (m + 1) (t + 1) ≃ Box m (t + 1) ⊕ Box (m + 1) t :=
        { toFun := fun x =>
            if h0 : x.val 0 = 0 then
              Sum.inl ⟨fun i => x.val i.succ, by
                have h := x.prop
                rw [Fin.sum_univ_succ, h0, zero_add] at h
                exact h⟩
            else
              Sum.inr ⟨Function.update x.val 0 (x.val 0 - 1), by
                have h := x.prop
                rw [Fin.sum_univ_succ] at h ⊢
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
                omega⟩
          invFun := fun y => match y with
            | Sum.inl a => ⟨Fin.cons 0 a.val, by
                rw [Fin.sum_univ_succ]
                simpa using a.prop⟩
            | Sum.inr b => ⟨Function.update b.val 0 (b.val 0 + 1), by
                have h := b.prop
                rw [Fin.sum_univ_succ] at h ⊢
                simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
                omega⟩
          left_inv := fun x => by
            by_cases h0 : x.val 0 = 0
            · simp only [dite_eq_left h0]
              apply Box.ext
              funext i
              refine Fin.cases ?_ (fun j => by simp) i
              simpa using h0.symm
            · simp only [dite_eq_right h0]
              apply Box.ext
              funext i
              refine Fin.cases ?_ (fun j => by simp [Fin.succ_ne_zero]) i
              simp only [Function.update_self]
              omega
          right_inv := fun y => by
            cases y with
            | inl a =>
              simp only [Fin.cons_zero, dite_true, Sum.inl.injEq]
              apply Box.ext
              funext i
              simp
            | inr b =>
              have hne : Function.update b.val 0 (b.val 0 + 1) 0 ≠ 0 := by simp
              simp only [dite_eq_right hne, Sum.inr.injEq]
              apply Box.ext
              funext i
              refine Fin.cases ?_ (fun j => by simp [Fin.succ_ne_zero]) i
              simp }
      rw [Fintype.card_congr e, Fintype.card_sum, ihm (t + 1), iht]
      have h1 : t + 1 + (m + 1) = (t + 1 + m) + 1 := by omega
      have h2 : t + (m + 1) = t + 1 + m := by omega
      rw [h1, h2, Nat.choose_succ_succ]

/-- Weight `∑ i, (i + 1) * e_i` of a monomial exponent tuple. -/
@[expose] def boxWeight {m t : ℕ} (e : Box m t) : ℕ :=
  ∑ i : Fin m, (i.val + 1) * e.val i

@[expose] def boxKey {m t : ℕ} (e : Box m t) : ℕᵒᵈ ×ₗ List ℕ :=
  toLex (OrderDual.toDual (boxWeight e), List.ofFn e.val)

lemma boxKey_injective {m t : ℕ} : Function.Injective (@boxKey m t) := by
  intro a b h
  have h2 : List.ofFn a.val = List.ofFn b.val := by
    have := congrArg (fun x => (ofLex x).2) h
    simpa [boxKey] using this
  exact Box.ext (List.ofFn_injective h2)

/-- Linear order on `Box m t` by decreasing weight (with ties broken lexicographically). -/
noncomputable instance boxLinearOrder (m t : ℕ) : LinearOrder (Box m t) :=
  LinearOrder.lift' boxKey boxKey_injective

private lemma boxLt_of_weight_gt {m t : ℕ} {a b : Box m t} (h : boxWeight b < boxWeight a) :
    a < b := by
  change boxKey a < boxKey b
  exact Prod.Lex.left _ _ (OrderDual.toDual_lt_toDual.mpr h)

private def zeroBox (m t : ℕ) : Box m t := ⟨fun _ => 0, by simp⟩

private lemma decZero_mem {n t : ℕ} (e : Box (n + 1) t) (_h0 : e.val 0 ≠ 0) :
    ∑ i, Function.update e.val 0 (e.val 0 - 1) i ≤ t := by
  have h := e.prop
  rw [Fin.sum_univ_succ] at h ⊢
  simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
  omega

private lemma decZero_weight {n t : ℕ} (e : Box (n + 1) t) (h0 : e.val 0 ≠ 0) :
    boxWeight (⟨Function.update e.val 0 (e.val 0 - 1), decZero_mem e h0⟩ : Box (n + 1) t) + 1 =
      boxWeight e := by
  simp only [boxWeight, Fin.sum_univ_succ, Fin.val_zero, zero_add, one_mul,
    Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
  omega

private lemma shiftStep_mem {n t : ℕ} (e : Box (n + 1) t) (k : Fin n) (hk : e.val k.succ ≠ 0) :
    ∑ i, Function.update (Function.update e.val k.succ (e.val k.succ - 1))
      k.castSucc (e.val k.castSucc + 1) i ≤ t := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have hsum1 : ∑ i, Function.update e.val k.succ (e.val k.succ - 1) i + 1 = ∑ i, e.val i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
      ← Finset.add_sum_erase _ e.val (Finset.mem_univ k.succ)]
    simp only [Function.update_self]
    have heq : ∑ x ∈ Finset.univ.erase k.succ,
        Function.update e.val k.succ (e.val k.succ - 1) x =
        ∑ x ∈ Finset.univ.erase k.succ, e.val x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
    rw [heq]
    omega
  have hsum2 :
      ∑ i, Function.update (Function.update e.val k.succ (e.val k.succ - 1))
        k.castSucc (e.val k.castSucc + 1) i =
      ∑ i, Function.update e.val k.succ (e.val k.succ - 1) i + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase _ (Function.update e.val k.succ (e.val k.succ - 1))
        (Finset.mem_univ k.castSucc)]
    simp only [Function.update_self, Function.update_of_ne hne]
    have heq : ∑ x ∈ Finset.univ.erase k.castSucc,
        Function.update (Function.update e.val k.succ (e.val k.succ - 1))
          k.castSucc (e.val k.castSucc + 1) x =
        ∑ x ∈ Finset.univ.erase k.castSucc,
          Function.update e.val k.succ (e.val k.succ - 1) x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
    rw [heq]
    omega
  rw [hsum2, hsum1]
  exact e.prop

private lemma shiftStep_weight {n t : ℕ} (e : Box (n + 1) t) (k : Fin n) (hk : e.val k.succ ≠ 0) :
    boxWeight (⟨Function.update (Function.update e.val k.succ (e.val k.succ - 1))
      k.castSucc (e.val k.castSucc + 1), shiftStep_mem e k hk⟩ : Box (n + 1) t) + 1 =
      boxWeight e := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  let f1 := Function.update e.val k.succ (e.val k.succ - 1)
  let f2 := Function.update f1 k.castSucc (e.val k.castSucc + 1)
  have hw1 : ∑ i : Fin (n + 1), (i.val + 1) * f1 i + (k.val + 2) =
      ∑ i : Fin (n + 1), (i.val + 1) * e.val i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
      ← Finset.add_sum_erase _ (fun i : Fin (n + 1) => (i.val + 1) * e.val i)
        (Finset.mem_univ k.succ)]
    simp only [f1, Function.update_self, Fin.val_succ]
    have heq : ∑ x ∈ Finset.univ.erase k.succ,
        (x.val + 1) * Function.update e.val k.succ (e.val k.succ - 1) x =
        ∑ x ∈ Finset.univ.erase k.succ, (x.val + 1) * e.val x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
    rw [heq]
    have hmul : (k.val + 1 + 1) * (e.val k.succ - 1) + (k.val + 2) =
        (k.val + 1 + 1) * e.val k.succ := by
      have hpos : 1 ≤ e.val k.succ := Nat.one_le_iff_ne_zero.mpr hk
      zify [hpos]
      ring
    omega
  have hw2 : ∑ i : Fin (n + 1), (i.val + 1) * f2 i =
      ∑ i : Fin (n + 1), (i.val + 1) * f1 i + (k.val + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase _ (fun i : Fin (n + 1) => (i.val + 1) * f1 i)
        (Finset.mem_univ k.castSucc)]
    simp only [f2, f1, Function.update_self, Function.update_of_ne hne, Fin.val_castSucc]
    have heq : ∑ x ∈ Finset.univ.erase k.castSucc,
        (x.val + 1) * Function.update (Function.update e.val k.succ (e.val k.succ - 1))
          k.castSucc (e.val k.castSucc + 1) x =
        ∑ x ∈ Finset.univ.erase k.castSucc,
          (x.val + 1) * Function.update e.val k.succ (e.val k.succ - 1) x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
    rw [heq]
    ring
  change ∑ i : Fin (n + 1), (i.val + 1) * f2 i + 1 = ∑ i : Fin (n + 1), (i.val + 1) * e.val i
  omega

/-- Residue matrix at `a = 1` (representing `-∂_{y_1}` on monomials). -/
noncomputable def polylogResOne (p n t : ℕ) [Fact p.Prime] :
    Matrix (Box (n + 1) t) (Box (n + 1) t) (ZMod p) :=
  Matrix.of fun e e' =>
    if e.val 0 ≠ 0 ∧ e'.val = Function.update e.val 0 (e.val 0 - 1) then
      -((e.val 0 : ℕ) : ZMod p)
    else 0

/-- Residue matrix at `a = 0` (representing `L = ∑ y_{i-1} ∂_{y_i}` on monomials). -/
noncomputable def polylogResZero (p n t : ℕ) [Fact p.Prime] :
    Matrix (Box (n + 1) t) (Box (n + 1) t) (ZMod p) :=
  Matrix.of fun e e' =>
    ∑ k : Fin n,
      if e.val k.succ ≠ 0 ∧
          e'.val = Function.update (Function.update e.val k.succ (e.val k.succ - 1))
            k.castSucc (e.val k.castSucc + 1) then
        ((e.val k.succ : ℕ) : ZMod p)
      else 0

/-- Residue family for `{0, 1}` attached to the finite-polylogarithm monomial system. -/
noncomputable def polylogRes (p n t : ℕ) [Fact p.Prime] :
    ZMod p → Matrix (Box (n + 1) t) (Box (n + 1) t) (ZMod p) :=
  fun a => if a = 0 then polylogResZero p n t else if a = 1 then polylogResOne p n t else 0

private lemma polylogRes_tri (p n t : ℕ) [Fact p.Prime] :
    ∀ a ∈ ({0, 1} : Finset (ZMod p)), ∀ i j : Box (n + 1) t,
      j ≤ i → polylogRes p n t a i j = 0 := by
  intro a ha i j hij
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  rcases Finset.mem_insert.mp ha with rfl | ha1
  · simp only [polylogRes, ite_true, polylogResZero, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · exfalso
      have hw := shiftStep_weight i k h.1
      have hjeq : j = ⟨Function.update (Function.update i.val k.succ (i.val k.succ - 1))
          k.castSucc (i.val k.castSucc + 1), shiftStep_mem i k h.1⟩ := Box.ext h.2
      have hlt : i < j := boxLt_of_weight_gt (by rw [hjeq]; omega)
      exact not_lt_of_ge hij hlt
    · rfl
  · have ha1' : a = 1 := Finset.mem_singleton.mp ha1
    subst ha1'
    simp only [polylogRes, ite_eq_right h01.symm, ite_true, polylogResOne, Matrix.of_apply]
    split_ifs with h
    · exfalso
      have hw := decZero_weight i h.1
      have hjeq : j = ⟨Function.update i.val 0 (i.val 0 - 1), decZero_mem i h.1⟩ :=
        Box.ext h.2
      have hlt : i < j := boxLt_of_weight_gt (by rw [hjeq]; omega)
      exact not_lt_of_ge hij hlt
    · rfl

private lemma finsupp_sum_eq_sum {m : ℕ} (f : Fin m → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).sum (fun _ e => e) = ∑ i, f i := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private lemma polylogRes_joint (p n t : ℕ) [Fact p.Prime] (ht : t < p) :
    ∀ c : Box (n + 1) t → ZMod p,
      (∀ a ∈ ({0, 1} : Finset (ZMod p)), c ᵥ* polylogRes p n t a = 0) →
      ∀ j ≠ zeroBox (n + 1) t, c j = 0 := by
  classical
  intro c hc
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hc0 : c ᵥ* polylogResZero p n t = 0 := by
    have h := hc 0 (by simp)
    simpa [polylogRes] using h
  have hc1 : c ᵥ* polylogResOne p n t = 0 := by
    have h := hc 1 (by simp)
    simpa [polylogRes, h01.symm] using h
  let toFS : Box (n + 1) t → (Fin (n + 1) →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm e.val
  have htoFS_inj : Function.Injective toFS := fun a b h =>
    Box.ext (Finsupp.equivFunOnFinite.symm.injective h)
  let g : MvPolynomial (Fin (n + 1)) (ZMod p) :=
    ∑ e : Box (n + 1) t, MvPolynomial.monomial (toFS e) (c e)
  have hg_coeff (d : Fin (n + 1) →₀ ℕ) :
      g.coeff d = if hd : ∑ i, d i ≤ t then c ⟨fun i => d i, hd⟩ else 0 := by
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : ∑ i, d i ≤ t
    · rw [dite_eq_left hd]
      let e0 : Box (n + 1) t := ⟨fun i => d i, hd⟩
      have he0 : toFS e0 = d := by ext i; rfl
      rw [Finset.sum_eq_single e0]
      · simp [he0, e0]
      · intro e _ hne
        have : toFS e ≠ d := fun h => hne (htoFS_inj (h.trans he0.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ e0) h
    · rw [dite_eq_right hd]
      refine Finset.sum_eq_zero fun e _ => ?_
      have : toFS e ≠ d := by
        intro h
        apply hd
        have heq : ∀ i, d i = e.val i := fun i => by rw [← h]; rfl
        simpa [heq] using e.prop
      simp [this]
  have hg_deg : g.totalDegree < p := by
    refine lt_of_le_of_lt ?_ ht
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun d hd => ?_
    have hne : g.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hg_coeff] at hne
    by_cases hle : ∑ i, d i ≤ t
    · rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    · rw [dite_eq_right hle] at hne
      exact absurd rfl hne
  have hp1 : MvPolynomial.pderiv 0 g = 0 := by
    refine MvPolynomial.ext _ _ fun (d : Fin (n + 1) →₀ ℕ) => ?_
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hg_coeff]
    let d1 : Fin (n + 1) →₀ ℕ := d + Finsupp.single 0 1
    by_cases hsum : ∑ i, d1 i ≤ t
    · rw [dite_eq_left hsum]
      have hd_le : ∑ i, d i ≤ t := by
        have : ∑ i, d i ≤ ∑ i, d1 i :=
          Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
        exact this.trans hsum
      let e' : Box (n + 1) t := ⟨fun i => d i, hd_le⟩
      let e1 : Box (n + 1) t := ⟨fun i => d1 i, hsum⟩
      have he1_0 : e1.val 0 = d 0 + 1 := by simp [e1, d1]
      have hvec := congrFun hc1 e'
      simp only [vecMul, dotProduct, polylogResOne, Matrix.of_apply, Pi.zero_apply] at hvec
      have hsum_eq : ∑ e : Box (n + 1) t, c e *
          (if e.val 0 ≠ 0 ∧ e'.val = Function.update e.val 0 (e.val 0 - 1) then
            -((e.val 0 : ℕ) : ZMod p)
          else 0) = -(c e1 * ((d 0 : ZMod p) + 1)) := by
        rw [Finset.sum_eq_single e1]
        · have hcond : e1.val 0 ≠ 0 ∧ e'.val = Function.update e1.val 0 (e1.val 0 - 1) := by
            refine ⟨by omega, funext fun i => ?_⟩
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [e', e1, d1]
            · simp [e', e1, d1, Fin.succ_ne_zero]
          rw [ite_eq_left hcond, he1_0, Nat.cast_add, Nat.cast_one]
          ring
        · intro e _ hne
          split_ifs with h
          · exfalso
            apply hne
            apply Box.ext
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · have hi := congrFun h.2 0
              simp only [Function.update_self, e'] at hi
              simp only [e1, d1, Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            · have hi := congrFun h.2 j.succ
              simp only [Function.update_of_ne (Fin.succ_ne_zero j), e'] at hi
              simp only [e1, d1, Finsupp.add_apply, Finsupp.single_apply,
                ite_eq_right (Fin.succ_ne_zero j).symm, add_zero]
              exact hi.symm
          · simp
        · intro h; exact absurd (Finset.mem_univ e1) h
      rw [hsum_eq, neg_eq_zero] at hvec
      exact hvec
    · rw [dite_eq_right hsum, zero_mul]
  have hcoeff_X_mul (i : Fin (n + 1)) (q : MvPolynomial (Fin (n + 1)) (ZMod p))
      (d : Fin (n + 1) →₀ ℕ) :
      (MvPolynomial.X i * q).coeff d =
        if d i = 0 then 0 else q.coeff (d - Finsupp.single i 1) := by
    rw [mul_comm, MvPolynomial.coeff_mul_X']
    by_cases hdi : d i = 0
    · simp [hdi]
    · simp [hdi, Finsupp.mem_support_iff]
  have hp0 : lower g = 0 := by
    refine MvPolynomial.ext _ _ fun (d : Fin (n + 1) →₀ ℕ) => ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [lower, MvPolynomial.coeff_sum, hcoeff_X_mul, MvPolynomial.coeff_pderiv]
    by_cases hd_le : ∑ i, d i ≤ t
    · let e' : Box (n + 1) t := ⟨fun i => d i, hd_le⟩
      have hvec := congrFun hc0 e'
      simp only [vecMul, dotProduct, polylogResZero, Matrix.of_apply, Pi.zero_apply,
        Finset.mul_sum] at hvec
      rw [Finset.sum_comm] at hvec
      rw [← hvec]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hdk : d k.castSucc = 0
      · rw [ite_eq_left hdk, hvec]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with h
        · exfalso
          have h0 := congrFun h.2 k.castSucc
          simp only [Function.update_self, e'] at h0
          omega
        · simp
      · rw [ite_eq_right hdk]
        let d' := d - Finsupp.single k.castSucc 1 + Finsupp.single k.succ 1
        have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
        have hd'_sum : ∑ i, d' i ≤ t := by
          have heq : ∑ i, d' i = ∑ i, d i := by
            have h1 : ∀ i, d' i = Function.update
                (Function.update (fun j => d j) k.castSucc (d k.castSucc - 1))
                k.succ (d k.succ + 1) i := by
              intro i
              by_cases h1 : i = k.succ
              · subst h1
                simp [d', hne.symm]
              · by_cases h2 : i = k.castSucc
                · subst h2
                  simp [d', hne]
                · simp [d', h1, h2]
            simp_rw [h1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
              ← Finset.add_sum_erase _ (fun j => d j) (Finset.mem_univ k.succ)]
            simp only [Function.update_self]
            have hmem : k.castSucc ∈ Finset.univ.erase k.succ :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => d j) hmem]
            simp only [Function.update_of_ne hne, Function.update_self]
            have hrest : ∑ x ∈ (Finset.univ.erase k.succ).erase k.castSucc,
                Function.update (Function.update (fun j => d j) k.castSucc (d k.castSucc - 1))
                  k.succ (d k.succ + 1) x =
                ∑ x ∈ (Finset.univ.erase k.succ).erase k.castSucc, d x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx1 := (Finset.mem_erase.mp hx).1
              have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [Function.update_of_ne hx2, Function.update_of_ne hx1]
            rw [hrest]
            omega
          rw [heq]; exact hd_le
        let ek : Box (n + 1) t := ⟨fun i => d' i, hd'_sum⟩
        have hek_succ : ek.val k.succ = d k.succ + 1 := by
          simp [ek, d', hne.symm]
        have hg_d' : g.coeff d' = c ek := by rw [hg_coeff, dite_eq_left hd'_sum]
        rw [hg_d']
        symm
        rw [Finset.sum_eq_single ek]
        · have hcond : ek.val k.succ ≠ 0 ∧
              e'.val = Function.update (Function.update ek.val k.succ (ek.val k.succ - 1))
                k.castSucc (ek.val k.castSucc + 1) := by
            refine ⟨by omega, funext fun i => ?_⟩
            by_cases h1 : i = k.castSucc
            · subst h1
              simp only [e', ek, d', Function.update_self, Finsupp.add_apply,
                Finsupp.tsub_apply, Finsupp.single_apply, ite_true, ite_eq_right hne.symm,
                add_zero]
              omega
            · by_cases h2 : i = k.succ
              · subst h2
                simp only [e', ek, d', Function.update_of_ne h1, Function.update_self,
                  Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                  ite_eq_right hne, ite_true, tsub_zero]
                omega
              · simp [e', ek, d', Function.update_of_ne h1, Function.update_of_ne h2,
                  Finsupp.single_apply, Ne.symm h1, Ne.symm h2]
          rw [ite_eq_left hcond, hek_succ]
          have hsub : (d - Finsupp.single k.castSucc (1 : ℕ)) k.succ = d k.succ := by
            simp [hne]
          rw [hsub, Nat.cast_add, Nat.cast_one]
        · intro e _ hne_e
          split_ifs with h
          · exfalso
            apply hne_e
            apply Box.ext
            funext i
            have hi := congrFun h.2 i
            by_cases h1 : i = k.castSucc
            · subst h1
              simp only [e', Function.update_self] at hi
              simp only [ek, d', Finsupp.add_apply, Finsupp.tsub_apply,
                Finsupp.single_apply, ite_true, ite_eq_right hne.symm, add_zero]
              omega
            · by_cases h2 : i = k.succ
              · subst h2
                simp only [e', Function.update_of_ne h1, Function.update_self] at hi
                simp only [ek, d', Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_apply, ite_eq_right hne, ite_true, tsub_zero]
                omega
              · simp only [e', Function.update_of_ne h1, Function.update_of_ne h2] at hi
                simp only [ek, d', Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_apply, ite_eq_right (Ne.symm h1), tsub_zero,
                  ite_eq_right (Ne.symm h2), add_zero]
                exact hi.symm
          · simp
        · intro h; exact absurd (Finset.mem_univ ek) h
    · refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hdk : d k.castSucc = 0
      · simp [hdk]
      · rw [ite_eq_right hdk, hg_coeff]
        have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
        let d' := d - Finsupp.single k.castSucc 1 + Finsupp.single k.succ 1
        have hgt : ¬ ∑ i, d' i ≤ t := by
          have heq : ∑ i, d' i = ∑ i, d i := by
            have h1 : ∀ i, d' i = Function.update
                (Function.update (fun j => d j) k.castSucc (d k.castSucc - 1))
                k.succ (d k.succ + 1) i := by
              intro i
              by_cases h1 : i = k.succ
              · subst h1; simp [d', hne.symm]
              · by_cases h2 : i = k.castSucc
                · subst h2; simp [d', hne]
                · simp [d', h1, h2]
            simp_rw [h1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
              ← Finset.add_sum_erase _ (fun j => d j) (Finset.mem_univ k.succ)]
            simp only [Function.update_self]
            have hmem : k.castSucc ∈ Finset.univ.erase k.succ :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => d j) hmem]
            simp only [Function.update_of_ne hne, Function.update_self]
            have hrest : ∑ x ∈ (Finset.univ.erase k.succ).erase k.castSucc,
                Function.update (Function.update (fun j => d j) k.castSucc (d k.castSucc - 1))
                  k.succ (d k.succ + 1) x =
                ∑ x ∈ (Finset.univ.erase k.succ).erase k.castSucc, d x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx1 := (Finset.mem_erase.mp hx).1
              have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [Function.update_of_ne hx2, Function.update_of_ne hx1]
            rw [hrest]
            omega
          rw [heq]; exact hd_le
        rw [dite_eq_right hgt, zero_mul]
  have hconst := horizontal_top_constant g hg_deg hp1 hp0
  intro j hj
  have h0 : toFS j ≠ 0 := by
    intro h
    apply hj
    exact htoFS_inj (h.trans (by ext i; rfl))
  have hc_j : g.coeff (toFS j) = c j := by
    rw [hg_coeff]
    have hsum : ∑ i, (toFS j) i ≤ t := j.prop
    rw [dite_eq_left hsum]
    rfl
  rw [← hc_j, hconst]
  simp [MvPolynomial.coeff_C, Ne.symm h0]

/-- The finite-polylogarithm monomial vector `w_e = ∏_i ℓ_{i+1}(X)^{e_i}`. -/
noncomputable def polylogVec (p n t : ℕ) [Fact p.Prime] (e : Box (n + 1) t) :
    Polynomial (ZMod p) :=
  ∏ i : Fin (n + 1), finiteLi p (i.val + 1) ^ e.val i

private lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * (f i).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring

private lemma polylogVec_jet (p n t : ℕ) [Fact p.Prime] (e : Box (n + 1) t) :
    X ^ p ∣ poleProduct (insert (0 : ZMod p) {0, 1}) * (polylogVec p n t e).derivative -
      (polyConnectionMatrix ({0, 1} : Finset (ZMod p)) (polylogRes p n t) *ᵥ
        polylogVec p n t) e := by
  classical
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hins : insert (0 : ZMod p) ({0, 1} : Finset (ZMod p)) = {0, 1} := by simp
  have hT : poleProduct ({0, 1} : Finset (ZMod p)) = X * (X - 1) := by
    simp [poleProduct, Finset.prod_pair h01]
  have hT0 : poleProduct (({0, 1} : Finset (ZMod p)).erase 0) = X - 1 := by
    have : ({0, 1} : Finset (ZMod p)).erase 0 = {1} := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ h01.symm, Or.inr h⟩⟩
    simp [this, poleProduct]
  have hT1 : poleProduct (({0, 1} : Finset (ZMod p)).erase 1) = X := by
    have : ({0, 1} : Finset (ZMod p)).erase 1 = {0} := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ h01, Or.inl h⟩⟩
    simp [this, poleProduct]
  rw [hins, hT]
  have hconn :
      (polyConnectionMatrix ({0, 1} : Finset (ZMod p)) (polylogRes p n t) *ᵥ
        polylogVec p n t) e =
      (X - 1) * (∑ e' : Box (n + 1) t, C (polylogResZero p n t e e') * polylogVec p n t e') +
      X * (∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e') := by
    simp only [polyConnectionMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hins, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_pair h01]
    simp only [hT0, hT1, polylogRes, ite_true, ite_eq_right h01.symm, Finset.mul_sum, mul_assoc]
  rw [hconn]
  have hderiv : (polylogVec p n t e).derivative =
      ∑ i : Fin (n + 1),
        (∏ j ∈ Finset.univ.erase i, finiteLi p (j.val + 1) ^ e.val j) *
          (C ((e.val i : ℕ) : ZMod p) * finiteLi p (i.val + 1) ^ (e.val i - 1) *
            (finiteLi p (i.val + 1)).derivative) := by
    rw [polylogVec, derivative_finset_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_pow]
  rw [hderiv, Finset.mul_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add]
  have hterm0 :
      X ^ p ∣
        X * (X - 1) *
          ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
            (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1) *
              (finiteLi p 1).derivative)) -
        X * (∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e') := by
    by_cases h0 : e.val 0 = 0
    · have hsum0 : ∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e' = 0 :=
        Finset.sum_eq_zero fun e' _ => by simp [polylogResOne, h0]
      simp [h0, hsum0]
    · let e1 : Box (n + 1) t := ⟨Function.update e.val 0 (e.val 0 - 1), decZero_mem e h0⟩
      have hsum1 :
          ∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e' =
          C (-((e.val 0 : ℕ) : ZMod p)) * polylogVec p n t e1 := by
        rw [Finset.sum_eq_single e1]
        · simp [polylogResOne, h0, e1]
        · intro e' _ hne
          have : ¬ (e.val 0 ≠ 0 ∧ e'.val = Function.update e.val 0 (e.val 0 - 1)) := by
            rintro ⟨_, heq⟩
            exact hne (Box.ext heq)
          simp [polylogResOne, this]
        · intro h; exact absurd (Finset.mem_univ e1) h
      rw [hsum1]
      have hvec1 : polylogVec p n t e1 =
          (∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
            finiteLi p 1 ^ (e.val 0 - 1) := by
        rw [polylogVec, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [e1, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hvec1]
      have hfirst : X * (X - 1) * (finiteLi p 1).derivative = X ^ p - X := by
        have h := finiteLi_first p
        linear_combination -h
      have hdiff :
          X * (X - 1) *
            ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
              (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1) *
                (finiteLi p 1).derivative)) -
          X * (C (-((e.val 0 : ℕ) : ZMod p)) *
            ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
              finiteLi p 1 ^ (e.val 0 - 1))) =
          X ^ p * ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
            (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1))) := by
        rw [map_neg]
        linear_combination
          ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
            (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1))) * hfirst
      rw [hdiff]
      exact dvd_mul_right _ _
  have hterm_succ :
      ∑ k : Fin n,
        X * (X - 1) *
          ((∏ j ∈ Finset.univ.erase k.succ, finiteLi p (j.val + 1) ^ e.val j) *
            (C ((e.val k.succ : ℕ) : ZMod p) * finiteLi p (k.succ.val + 1) ^ (e.val k.succ - 1) *
              (finiteLi p (k.succ.val + 1)).derivative)) =
      (X - 1) * (∑ e' : Box (n + 1) t, C (polylogResZero p n t e e') * polylogVec p n t e') := by
    simp only [polylogResZero, Matrix.of_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : e.val k.succ = 0
    · simp [hk]
    · let ek : Box (n + 1) t :=
        ⟨Function.update (Function.update e.val k.succ (e.val k.succ - 1))
          k.castSucc (e.val k.castSucc + 1), shiftStep_mem e k hk⟩
      have hsumk :
          ∑ e' : Box (n + 1) t,
            C (if e.val k.succ ≠ 0 ∧
              e'.val = Function.update (Function.update e.val k.succ (e.val k.succ - 1))
                k.castSucc (e.val k.castSucc + 1) then
              ((e.val k.succ : ℕ) : ZMod p) else 0) * polylogVec p n t e' =
          C ((e.val k.succ : ℕ) : ZMod p) * polylogVec p n t ek := by
        rw [Finset.sum_eq_single ek]
        · simp [hk, ek]
        · intro e' _ hne
          have : ¬ (e.val k.succ ≠ 0 ∧
              e'.val = Function.update (Function.update e.val k.succ (e.val k.succ - 1))
                k.castSucc (e.val k.castSucc + 1)) := by
            rintro ⟨_, heq⟩
            exact hne (Box.ext heq)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ ek) h
      rw [hsumk]
      have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
      have hmem : k.castSucc ∈ Finset.univ.erase k.succ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have hveck : polylogVec p n t ek =
          (∏ j ∈ Finset.univ.erase k.succ, finiteLi p (j.val + 1) ^ e.val j) *
            finiteLi p (k.succ.val + 1) ^ (e.val k.succ - 1) * finiteLi p (k.val + 1) := by
        rw [polylogVec, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k.succ),
          ← Finset.mul_prod_erase _ _ hmem]
        have hek_succ : ek.val k.succ = e.val k.succ - 1 := by
          simp [ek, Function.update_of_ne hne.symm]
        have hek_cast : ek.val k.castSucc = e.val k.castSucc + 1 := by
          simp [ek]
        rw [hek_succ, hek_cast, Fin.val_castSucc, pow_succ]
        have hrest :
            ∏ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
              finiteLi p (j.val + 1) ^ ek.val j =
            ∏ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
              finiteLi p (j.val + 1) ^ e.val j := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hj1 := (Finset.mem_erase.mp hj).1
          have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [ek, Function.update_of_ne hj1, Function.update_of_ne hj2]
        rw [hrest]
        have hlhs_split :
            ∏ j ∈ Finset.univ.erase k.succ, finiteLi p (j.val + 1) ^ e.val j =
            finiteLi p (k.val + 1) ^ e.val k.castSucc *
              ∏ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
                finiteLi p (j.val + 1) ^ e.val j := by
          rw [← Finset.mul_prod_erase _ _ hmem, Fin.val_castSucc]
        rw [hlhs_split]
        ring
      rw [hveck]
      have hstep : X * (finiteLi p (k.succ.val + 1)).derivative = finiteLi p (k.val + 1) := by
        simpa [Fin.val_succ] using finiteLi_step p (k.val + 1)
      linear_combination
        ((X - 1) * (∏ j ∈ Finset.univ.erase k.succ, finiteLi p (j.val + 1) ^ e.val j) *
          (C ((e.val k.succ : ℕ) : ZMod p) * finiteLi p (k.succ.val + 1) ^ (e.val k.succ - 1))) *
        hstep
  have hcombine :
      X * (X - 1) *
        ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
          (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1) *
            (finiteLi p 1).derivative)) +
      ∑ k : Fin n,
        X * (X - 1) *
          ((∏ j ∈ Finset.univ.erase k.succ, finiteLi p (j.val + 1) ^ e.val j) *
            (C ((e.val k.succ : ℕ) : ZMod p) * finiteLi p (k.succ.val + 1) ^ (e.val k.succ - 1) *
              (finiteLi p (k.succ.val + 1)).derivative)) -
      ((X - 1) * (∑ e' : Box (n + 1) t, C (polylogResZero p n t e e') * polylogVec p n t e') +
        X * (∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e')) =
      X * (X - 1) *
        ((∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), finiteLi p (j.val + 1) ^ e.val j) *
          (C ((e.val 0 : ℕ) : ZMod p) * finiteLi p 1 ^ (e.val 0 - 1) *
            (finiteLi p 1).derivative)) -
      X * (∑ e' : Box (n + 1) t, C (polylogResOne p n t e e') * polylogVec p n t e') := by
    rw [hterm_succ]
    ring
  rw [hcombine]
  exact hterm0

/-- **Corollary 2.1 (`cor:box`)**: for every prime `p`, `n ≥ 1` (written `n + 1`),
and degrees `t, A` with `N = C(t + n + 1, n + 1)`, `t < p`, and `H = N * A + C(N, 2) < p`,
every nonzero `f ∈ 𝔽_p[X][y_1, …, y_{n+1}]` of `X`-degree at most `A` and total
`y`-degree at most `t` satisfies `X^(H + 1) ∤ f(X, ℓ_1(X), …, ℓ_{n+1}(X))`. -/
theorem polylog_box_zero_estimate (p n t A : ℕ) [Fact p.Prime]
    (ht : t < p)
    (hH : (t + (n + 1)).choose (n + 1) * A + ((t + (n + 1)).choose (n + 1)).choose 2 < p)
    (f : MvPolynomial (Fin (n + 1)) (Polynomial (ZMod p))) (hf : f ≠ 0)
    (hA : ∀ m, (f.coeff m).natDegree ≤ A) (hfdeg : f.totalDegree ≤ t) :
    ¬ X ^ ((t + (n + 1)).choose (n + 1) * A + ((t + (n + 1)).choose (n + 1)).choose 2 + 1) ∣
      MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) f := by
  classical
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hcard_s : (insert (0 : ZMod p) ({0, 1} : Finset (ZMod p))).card = 2 := by
    have : insert (0 : ZMod p) ({0, 1} : Finset (ZMod p)) = {0, 1} := by simp
    rw [this, Finset.card_pair h01]
  have hcard_J : Fintype.card (Box (n + 1) t) = (t + (n + 1)).choose (n + 1) :=
    card_box (n + 1) t
  let P : Box (n + 1) t → Polynomial (ZMod p) :=
    fun e => f.coeff (Finsupp.equivFunOnFinite.symm e.val)
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hf
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hd : ∑ i, d i ≤ t
    · have h := congrFun h0 ⟨fun i => d i, hd⟩
      simpa [P] using h
    · by_contra hc
      have hmem := MvPolynomial.mem_support_iff.mpr hc
      have hle := MvPolynomial.le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
      exact hd (hle.trans hfdeg)
  have hPA : ∀ e, (P e).natDegree ≤ A := fun e => hA _
  have hH' :
      Fintype.card (Box (n + 1) t) * A +
        ((insert (0 : ZMod p) ({0, 1} : Finset (ZMod p))).card - 1) *
          (Fintype.card (Box (n + 1) t)).choose 2 < p := by
    simpa [hcard_J, hcard_s] using hH
  have hw_unit : polylogVec p n t (zeroBox (n + 1) t) = 1 := by
    simp [polylogVec, zeroBox]
  have hres := cyclic_logarithmic_zero_estimate
    (J := Box (n + 1) t)
    ({0, 1} : Finset (ZMod p)) (polylogRes p n t) (zeroBox (n + 1) t)
    (polylogRes_tri p n t) (polylogRes_joint p n t ht)
    P hP_ne A hPA hH' (polylogVec p n t) hw_unit (polylogVec_jet p n t)
  have heval : P ⬝ᵥ polylogVec p n t =
      MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) f := by
    rw [MvPolynomial.eval_eq', dotProduct]
    have hsupp : f.support ⊆ Finset.univ.image
        (fun e : Box (n + 1) t => Finsupp.equivFunOnFinite.symm e.val) := by
      intro d hd
      have hle := (MvPolynomial.le_totalDegree hd).trans hfdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
      exact Finset.mem_image.mpr ⟨⟨fun i => d i, hle⟩, Finset.mem_univ _, by ext i; rfl⟩
    symm
    rw [Finset.sum_subset hsupp]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun e _ => ?_
        simp only [P, polylogVec]
        congr 1
      · intro a _ b _ h
        exact Box.ext (Finsupp.equivFunOnFinite.symm.injective h)
    · intro d _ hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
  rw [heval, hcard_J, hcard_s] at hres
  simpa using hres

/-- In particular, under the hypotheses of Corollary 2.1, `X^p` does not divide
`f(X, ℓ_1(X), …, ℓ_{n+1}(X))`. -/
theorem polylog_box_not_dvd_X_pow_p (p n t A : ℕ) [Fact p.Prime]
    (ht : t < p)
    (hH : (t + (n + 1)).choose (n + 1) * A + ((t + (n + 1)).choose (n + 1)).choose 2 < p)
    (f : MvPolynomial (Fin (n + 1)) (Polynomial (ZMod p))) (hf : f ≠ 0)
    (hA : ∀ m, (f.coeff m).natDegree ≤ A) (hfdeg : f.totalDegree ≤ t) :
    ¬ X ^ p ∣ MvPolynomial.eval (fun i : Fin (n + 1) => finiteLi p (i.val + 1)) f := by
  intro hdiv
  exact polylog_box_zero_estimate p n t A ht hH f hf hA hfdeg
    ((pow_dvd_pow X hH).trans hdiv)

end ChabautyKimDiscs.PolylogBoxEstimate
