module

public import ChabautyKimDiscs.PolylogZeroEstimate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-!
# Triangular logarithmic systems over a prime field

The residue calculation classifies horizontal rows of bounded degree. The matrix theorem
uses this classification for a stable row space with a nonzero pivot minor. The final
lemmas treat truncated jets and the two chains in the quadratic lower-bound example.
-/

public section

namespace ChabautyKimDiscs.LogarithmicZeroEstimate

open Polynomial Matrix
open scoped Matrix
open ChabautyKimDiscs.PolylogZeroEstimate

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "K" => RatFunc (ZMod p)

noncomputable abbrev liftPoly := algebraMap (Polynomial k) K

/-- Denominator of the logarithmic connection with the specified finite poles. -/
@[expose] noncomputable def poleProduct (s : Finset k) : Polynomial k :=
  ∏ a ∈ s, (X - C a)

private theorem poleProduct_ne_zero (s : Finset k) : poleProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a

private theorem eval_erased (s : Finset k) (a : k) :
    (poleProduct (s.erase a)).eval a ≠ 0 := by
  simp only [poleProduct, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
  exact fun b hb => sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm

/-- With all simple poles cleared, evaluate the numerator at each pole to
recover its residue. A rational derivative of bounded denominator height
cannot have any of these residues. -/
theorem finite_residues (s : Finset k) (c : k → k) (u v : Polynomial k)
    (hv : v ≠ 0) (hd : v.natDegree < p) (hc : IsCoprime u v)
    (he : poleProduct s * (u.derivative * v - u * v.derivative) =
      (∑ a ∈ s, C (c a) * poleProduct (s.erase a)) * v ^ 2) :
    ∀ a ∈ s, c a = 0 := by
  intro a ha
  have factor := Finset.mul_prod_erase s (fun b => X - C b) ha
  have e := no_simple_pole a u v (poleProduct (s.erase a)) _ hv hd hc (eval_erased s a)
    (by simpa only [poleProduct, factor] using he)
  rw [eval_finsetSum] at e
  rw [Finset.sum_eq_single a] at e
  · have e' : c a * (poleProduct (s.erase a)).eval a = 0 := by
      simpa only [poleProduct, eval_mul, eval_C] using e
    exact (mul_eq_zero.mp e').resolve_right (eval_erased s a)
  · intro b hb hba
    have hab : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero hab (sub_self a), mul_zero]
  · simp [ha]

private noncomputable def crossDeriv (x : K) :=
  x.num.derivative * x.denom - x.num * x.denom.derivative

/-- The quotient-rule derivative over the rational function field. -/
noncomputable def slope (x : K) : K := liftPoly (crossDeriv x) / liftPoly (x.denom ^ 2)

private theorem scalar_of_log_derivative (s : Finset k) (c : k → k) (x : K)
    (hn : x.num.natDegree < p) (hd : x.denom.natDegree < p)
    (he : liftPoly (poleProduct s) * slope x =
      ∑ a ∈ s, RatFunc.C (c a) * liftPoly (poleProduct (s.erase a))) :
    x = RatFunc.C (x.num.coeff 0) ∧ ∀ a ∈ s, c a = 0 := by
  have hv : liftPoly (x.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ x.denom_ne_zero)
  have eq : poleProduct s * crossDeriv x =
      (∑ a ∈ s, C (c a) * poleProduct (s.erase a)) * x.denom ^ 2 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_sum, RatFunc.algebraMap_C]
    apply (div_eq_iff hv).mp
    simpa only [slope, mul_div_assoc] using he
  have residues := finite_residues s c _ _ x.denom_ne_zero hd x.isCoprime_num_denom eq
  have hz : poleProduct s * crossDeriv x = 0 := by
    rw [eq, Finset.sum_eq_zero (fun a ha => by simp [residues a ha]), zero_mul]
  have hcross := (mul_eq_zero.mp hz).resolve_left (poleProduct_ne_zero s)
  obtain ⟨hu, hv'⟩ := horizontal_fraction x.num x.denom x.denom_ne_zero
    x.isCoprime_num_denom hn hd (sub_eq_zero.mp hcross)
  have h1 : x.denom.coeff 0 = 1 := by
    have hm := x.monic_denom
    rw [hv'] at hm
    simpa [Monic] using hm
  refine ⟨?_, residues⟩
  calc
    x = liftPoly x.num / liftPoly x.denom := x.num_div_denom.symm
    _ = RatFunc.C (x.num.coeff 0) := by
      conv_lhs => rw [hu, hv', h1]
      simp [liftPoly, RatFunc.algebraMap_C]

/-- A horizontal row of height below p in a strictly triangular logarithmic
system is constant and is killed by every residue matrix. -/
theorem horizontal_row {ι : Type*} [Fintype ι] [LinearOrder ι] (s : Finset k)
    (N : k → Matrix ι ι k) (tri : ∀ a ∈ s, ∀ i j, j ≤ i → N a i j = 0)
    (h : ι → K) (hn : ∀ j, (h j).num.natDegree < p) (hd : ∀ j, (h j).denom.natDegree < p)
    (hor : ∀ j, liftPoly (poleProduct s) * slope (h j) =
      ∑ a ∈ s, (h ᵥ* (N a).map RatFunc.C) j * liftPoly (poleProduct (s.erase a))) :
    ∃ c : ι → k, h = RatFunc.C ∘ c ∧ ∀ a ∈ s, c ᵥ* N a = 0 := by
  classical
  let c (j : ι) := (h j).num.coeff 0
  have steps (j : ι) : h j = RatFunc.C (c j) ∧ ∀ a ∈ s, (c ᵥ* N a) j = 0 := by
    apply WellFounded.induction wellFounded_lt j
    intro j ih
    apply scalar_of_log_derivative s (fun a => (c ᵥ* N a) j) _ (hn j) (hd j)
    rw [hor]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    rw [RatFunc.C.map_vecMul]
    apply Finset.sum_congr rfl
    intro i _
    change h i * RatFunc.C (N a i j) = RatFunc.C (c i) * RatFunc.C (N a i j)
    by_cases hij : i < j
    · rw [(ih i hij).1]
    · rw [tri a ha i j (le_of_not_gt hij), map_zero, mul_zero, mul_zero]
  exact ⟨c, funext fun j => (steps j).1, fun a ha => funext fun j => (steps j).2 a ha⟩

/-- The cleared logarithmic coefficient matrix; the sign corresponds to the
horizontal equation Q h' = sum_a (h N_a) Q_a. -/
noncomputable def connectionMatrix {ι : Type*} (s : Finset k) (N : k → Matrix ι ι k) :
    Matrix ι ι K := Matrix.of fun i j =>
  -(∑ a ∈ s, RatFunc.C (N a i j) * liftPoly (poleProduct (s.erase a)))

private theorem connection_action {ι : Type*} [Fintype ι] (s : Finset k)
    (N : k → Matrix ι ι k) (h : ι → K) (j : ι) :
    (h ᵥ* connectionMatrix s N) j =
      -(∑ a ∈ s, (h ᵥ* (N a).map RatFunc.C) j * liftPoly (poleProduct (s.erase a))) := by
  classical
  simp only [vecMul, dotProduct, connectionMatrix, of_apply, map_apply, mul_neg,
    Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- The matrix zero estimate with the horizontal-constants hypothesis
discharged. Stability refers to the rational span of the independent input rows. -/
theorem logarithmic_nonvanishing {ι J : Type*} [Nonempty ι] [Fintype ι]
    [Fintype J] [LinearOrder J] (s : Finset k) (N : k → Matrix J J k) (unitCol : J)
    (tri : ∀ a ∈ s, ∀ i j, j ≤ i → N a i j = 0)
    (joint : ∀ c : J → k, (∀ a ∈ s, c ᵥ* N a = 0) → ∀ j ≠ unitCol, c j = 0)
    (M : Matrix ι J (Polynomial k)) (d : ι → ℕ)
    (hi : LinearIndependent K (M.map liftPoly).row)
    (hd : ∀ i j, (M i j).natDegree ≤ d i) (hp : ∑ i, d i < p)
    (stable : ∀ h ∈ Submodule.span K (Set.range (M.map liftPoly).row),
      (fun j => liftPoly (poleProduct s) * slope (h j) + (h ᵥ* connectionMatrix s N) j) ∈
        Submodule.span K (Set.range (M.map liftPoly).row))
    (w : J → Polynomial k) (hw : w unitCol = 1) :
    ∃ i, ¬ X ^ ((∑ j, d j) + 1) ∣ (M *ᵥ w) i := by
  let δ (x : K) := liftPoly (poleProduct s) * slope x
  have hδ₀ : δ 0 = 0 := by simp [δ, slope, crossDeriv]
  have hδ₁ : δ 1 = 0 := by simp [δ, slope, crossDeriv]
  have hT (i j : J) (hij : j ≤ i) : connectionMatrix s N i j = 0 := by
    simp only [connectionMatrix, of_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun a ha => by rw [tri a ha i j hij, map_zero, zero_mul]
  obtain ⟨b, h, hh, hb, hor, q, hq, hdeg, hn⟩ :=
    exists_horizontal_row liftPoly M d hi hd δ hδ₀ hδ₁ _ hT stable
  have height (j : J) : (h j).num.natDegree < p ∧ (h j).denom.natDegree < p := by
    obtain ⟨n, hd', he⟩ := hn j
    obtain ⟨h₁, h₂⟩ := reduced_row_height (h j) n q hq he
    exact ⟨(h₁.trans hd').trans_lt hp, (h₂.trans hdeg).trans_lt hp⟩
  obtain ⟨c, hc, hN⟩ := horizontal_row s N tri h (fun j => (height j).1)
    (fun j => (height j).2) (fun j => by
      have he := hor j
      rwa [connection_action, ← sub_eq_add_neg, sub_eq_zero] at he)
  have hz (j : J) (hj : j ≠ unitCol) : h j = 0 := by
    simp [hc, Function.comp_def, joint c hN j hj]
  have beq : b = unitCol := by
    by_contra ne
    exact zero_ne_one ((hz b ne).symm.trans hb)
  subst b
  have hs : h = Pi.single unitCol 1 := by
    funext j
    by_cases he : j = unitCol
    · subst j; simpa using hb
    · simpa [he] using hz j he
  exact unit_row_nonvanishing liftPoly (RatFunc.algebraMap_injective k)
    M d unitCol hi hd (hs ▸ hh) w hw

/-- In coordinates centred at the jet, evaluation intertwines the cleared
row connection with scaled differentiation to the prescribed precision. -/
theorem jet_derivative_preserves {F J : Type*} [Field F] [Fintype J]
    (m : ℕ) (b : Polynomial F) (A : Matrix J J (Polynomial F))
    (v w : J → Polynomial F)
    (jet : ∀ j, X ^ m ∣ X * b * (w j).derivative - (A *ᵥ w) j)
    (van : X ^ m ∣ v ⬝ᵥ w) :
    X ^ m ∣ (fun j => X * b * (v j).derivative + (v ᵥ* A) j) ⬝ᵥ w := by
  have scaled := scaled_deriv_preserves m b _ van
  have defect : X ^ m ∣ ∑ j, v j * (X * b * (w j).derivative - (A *ᵥ w) j) :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (jet j) _
  convert dvd_sub scaled defect using 1
  simp only [dotProduct, derivative_sum, derivative_mul, Finset.mul_sum,
    add_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have assoc := Matrix.dotProduct_mulVec v A w
  simp only [dotProduct] at assoc
  rw [assoc]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Taylor coefficient constraints on a square array admit a nonzero
solution as long as fewer than n² coefficients are prescribed to vanish. -/
theorem word_jet_kernel {F : Type*} [Field F] {n j : ℕ} (hj : j < n * n)
    (T : (Fin n × Fin n → F) →ₗ[F] (Fin j → F)) :
    ∃ b, b ≠ 0 ∧ T b = 0 := by
  by_contra! h
  have hi : Function.Injective T := by
    intro x y e
    by_contra hxy
    exact h (x - y) (sub_ne_zero.mpr hxy) (by simp [e])
  have le := LinearMap.finrank_le_finrank_of_injective hi
  exact (Nat.not_le_of_gt hj) (by simpa [Module.finrank_pi_fintype] using le)

private theorem last_supported {F : Type*} [Field F] {n : ℕ} (v : Fin (n + 1) → F)
    (hv : ∀ i : Fin n, v i.castSucc = 0) :
    v = Pi.single (Fin.last n) (v (Fin.last n)) := by
  funext j
  refine Fin.lastCases (by simp) (fun i => ?_) j
  simp [hv, Fin.castSucc_ne_last]

/-- For two shift chains the first residue leaves just their terminal rows.
A nonzero last row of the cross-block matrix removes the first terminal row
from the joint kernel. -/
theorem two_chain_kernel {F : Type*} [Field F] {r s : ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (s + 1)) F) (hB : ∃ j, B (Fin.last r) j ≠ 0)
    (u : Fin (r + 1) → F) (v : Fin (s + 1) → F)
    (hu : ∀ i : Fin r, u i.castSucc = 0) (hv : ∀ i : Fin s, v i.castSucc = 0)
    (hcross : u ᵥ* B = 0) :
    u = 0 ∧ v = Pi.single (Fin.last s) (v (Fin.last s)) := by
  obtain ⟨j, hj⟩ := hB
  have he := congrFun hcross j
  rw [last_supported u hu] at he
  simp [vecMul, dotProduct, Pi.single_apply] at he
  have hz : u (Fin.last r) = 0 := he.resolve_right hj
  exact ⟨(last_supported u hu).trans (by simp [hz]), last_supported v hv⟩

/-! ### Cyclic differentiation and end-to-end Theorem 1.1 at centre 0 -/

private theorem slope_eq_div (u v : Polynomial k) (hv : v ≠ 0) :
    slope (liftPoly u / liftPoly v) =
      liftPoly (u.derivative * v - u * v.derivative) / liftPoly (v ^ 2) := by
  set x : K := liftPoly u / liftPoly v
  have hvd : liftPoly v ≠ 0 := RatFunc.algebraMap_ne_zero hv
  have hxd : liftPoly x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hmul : u * x.denom = x.num * v := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul]
    have h1 : x * liftPoly v = liftPoly u := div_mul_cancel₀ _ hvd
    have h2 : x * liftPoly x.denom = liftPoly x.num := by
      conv_lhs => arg 1; rw [← x.num_div_denom]
      exact div_mul_cancel₀ _ hxd
    calc
      liftPoly u * liftPoly x.denom = (x * liftPoly v) * liftPoly x.denom := by rw [h1]
      _ = (x * liftPoly x.denom) * liftPoly v := by ring
      _ = liftPoly x.num * liftPoly v := by rw [h2]
  have hderiv := congrArg Polynomial.derivative hmul
  simp only [Polynomial.derivative_mul] at hderiv
  have hpoly : crossDeriv x * v ^ 2 = (u.derivative * v - u * v.derivative) * x.denom ^ 2 := by
    dsimp [crossDeriv]
    linear_combination
      -(v * x.denom) * hderiv +
      (x.denom.derivative * v + x.denom * v.derivative) * hmul
  unfold slope
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 x.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hv))]
  simpa only [map_mul] using congrArg liftPoly hpoly

private theorem slope_liftPoly (u : Polynomial k) :
    slope (liftPoly u) = liftPoly u.derivative := by
  have h := slope_eq_div u 1 one_ne_zero
  simpa using h

private theorem slope_add (x y : K) : slope (x + y) = slope x + slope y := by
  have hx : liftPoly x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy : liftPoly y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hsum : x + y =
      liftPoly (x.num * y.denom + y.num * x.denom) / liftPoly (x.denom * y.denom) := by
    conv_lhs => rw [← x.num_div_denom, ← y.num_div_denom]
    rw [div_add_div _ _ hx hy]
    simp only [map_add, map_mul]
    ring
  rw [hsum, slope_eq_div _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)]
  unfold slope crossDeriv
  have hxy2 : liftPoly ((x.denom * y.denom) ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (mul_ne_zero x.denom_ne_zero y.denom_ne_zero))
  have hx2 : liftPoly (x.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 x.denom_ne_zero)
  have hy2 : liftPoly (y.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 y.denom_ne_zero)
  rw [div_add_div _ _ hx2 hy2, div_eq_div_iff hxy2 (mul_ne_zero hx2 hy2)]
  simp only [← map_mul, ← map_add]
  congr 1
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

private theorem slope_mul (x y : K) : slope (x * y) = slope x * y + x * slope y := by
  have hx : liftPoly x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy : liftPoly y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hprod : x * y = liftPoly (x.num * y.num) / liftPoly (x.denom * y.denom) := by
    conv_lhs => rw [← x.num_div_denom, ← y.num_div_denom]
    rw [div_mul_div_comm]
    simp only [map_mul]
  rw [hprod, slope_eq_div _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)]
  conv_rhs =>
    arg 1; arg 2; rw [← y.num_div_denom]
  conv_rhs =>
    arg 2; arg 1; rw [← x.num_div_denom]
  unfold slope crossDeriv
  have hxy2 : liftPoly ((x.denom * y.denom) ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (mul_ne_zero x.denom_ne_zero y.denom_ne_zero))
  have hx2 : liftPoly (x.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 x.denom_ne_zero)
  have hy2 : liftPoly (y.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 y.denom_ne_zero)
  rw [div_mul_div_comm, div_mul_div_comm,
    div_add_div _ _ (mul_ne_zero hx2 hy) (mul_ne_zero hx hy2),
    div_eq_div_iff hxy2 (mul_ne_zero (mul_ne_zero hx2 hy) (mul_ne_zero hx hy2))]
  simp only [← map_mul, ← map_add]
  congr 1
  simp only [Polynomial.derivative_mul]
  ring

/-- Polynomial connection matrix cleared by `T = poleProduct (insert 0 s)`. -/
@[expose] noncomputable def polyConnectionMatrix {J : Type*} (s : Finset k) (A : k → Matrix J J k) :
    Matrix J J (Polynomial k) :=
  ∑ a ∈ s, poleProduct ((insert 0 s).erase a) • (A a).map C

/-- One step of the cleared polynomial row derivation `D h = T h' + ∑_{a ∈ s} (T/(X-a)) h A_a`. -/
noncomputable def polyDerivStep {J : Type*} [Fintype J] (s : Finset k) (A : k → Matrix J J k)
    (h : J → Polynomial k) : J → Polynomial k :=
  fun j => poleProduct (insert 0 s) * (h j).derivative + (h ᵥ* polyConnectionMatrix s A) j

private theorem natDegree_poleProduct (t : Finset k) : (poleProduct t).natDegree = t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [poleProduct]
  | insert a t ha ih =>
    rw [poleProduct, Finset.prod_insert ha, ← poleProduct,
      Polynomial.natDegree_mul (X_sub_C_ne_zero a) (poleProduct_ne_zero t),
      Polynomial.natDegree_X_sub_C, ih, Finset.card_insert_of_notMem ha, add_comm]

private theorem polyDerivStep_natDegree {J : Type*} [Fintype J] (s : Finset k)
    (A : k → Matrix J J k) (h : J → Polynomial k) (m : ℕ)
    (hm : ∀ j, (h j).natDegree ≤ m) :
    ∀ j, (polyDerivStep s A h j).natDegree ≤ m + ((insert 0 s).card - 1) := by
  classical
  set d := (insert 0 s).card - 1
  have hcard : 1 ≤ (insert 0 s).card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 s⟩
  have hTdeg : (poleProduct (insert 0 s)).natDegree = d + 1 := by
    rw [natDegree_poleProduct]; omega
  intro j
  unfold polyDerivStep
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases hd0 : (h j).derivative = 0
    · simp [hd0]
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have hhd : (h j).derivative.natDegree + 1 ≤ (h j).natDegree := by
        have hne : (h j).natDegree ≠ 0 := by
          intro h0
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hd0
          exact hd0 rfl
        have := Polynomial.natDegree_derivative_le (h j)
        omega
      have hhj := hm j
      omega
  · simp only [vecMul, dotProduct, polyConnectionMatrix, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a ha => ?_)
    have ha' : a ∈ insert 0 s := Finset.mem_insert_of_mem ha
    have hdeg_e : (poleProduct ((insert 0 s).erase a)).natDegree = d := by
      rw [natDegree_poleProduct, Finset.card_erase_of_mem ha']
    have hdeg_c : (poleProduct ((insert 0 s).erase a) * C (A a i j)).natDegree ≤ d :=
      Polynomial.natDegree_mul_le.trans (by rw [hdeg_e, Polynomial.natDegree_C, add_zero])
    exact Polynomial.natDegree_mul_le.trans (add_le_add (hm i) hdeg_c)

private theorem liftPoly_polyDerivStep {J : Type*} [Fintype J] (s : Finset k)
    (A : k → Matrix J J k) (h : J → Polynomial k) :
    let factor : K := if (0 : k) ∈ s then 1 else liftPoly X
    ∀ j, liftPoly (polyDerivStep s A h j) =
      factor * (liftPoly (poleProduct s) * slope (liftPoly (h j)) +
        ((liftPoly ∘ h) ᵥ* connectionMatrix s (fun a => -A a)) j) := by
  classical
  intro factor j
  have hT_eq : poleProduct (insert 0 s) = (if (0 : k) ∈ s then 1 else X) * poleProduct s := by
    by_cases h0 : (0 : k) ∈ s
    · simp [h0, Finset.insert_eq_of_mem h0]
    · simp [h0, poleProduct, Finset.prod_insert h0]
  have herase_eq (a : k) (ha : a ∈ s) :
      poleProduct ((insert 0 s).erase a) =
        (if (0 : k) ∈ s then 1 else X) * poleProduct (s.erase a) := by
    by_cases h0 : (0 : k) ∈ s
    · simp [h0, Finset.insert_eq_of_mem h0]
    · have hne : (0 : k) ≠ a := fun h => h0 (h ▸ ha)
      have h0e : (0 : k) ∉ s.erase a := fun h => h0 (Finset.mem_of_mem_erase h)
      have heq : (insert (0 : k) s).erase a = insert 0 (s.erase a) := by
        ext x
        by_cases hx : x = 0 <;> simp [hx, hne]
      rw [heq]
      simp [h0, poleProduct, Finset.prod_insert h0e]
  have hfac_eq : liftPoly (if (0 : k) ∈ s then (1 : Polynomial k) else X) = factor := by
    by_cases h0 : (0 : k) ∈ s <;> simp [factor, h0]
  unfold polyDerivStep
  rw [map_add, slope_liftPoly, hT_eq, map_mul, map_mul, hfac_eq, mul_assoc, mul_add]
  congr 1
  have hlhs :
      liftPoly ((h ᵥ* polyConnectionMatrix s A) j) =
        ∑ a ∈ s, ∑ i : J,
          liftPoly (h i) *
            (liftPoly (poleProduct ((insert 0 s).erase a)) * RatFunc.C (A a i j)) := by
    simp only [vecMul, dotProduct, polyConnectionMatrix, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_sum, map_mul, RatFunc.algebraMap_C, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs :
      factor * ((liftPoly ∘ h) ᵥ* connectionMatrix s (fun a => -A a)) j =
        ∑ a ∈ s, ∑ i : J,
          factor * (liftPoly (h i) * RatFunc.C (A a i j) * liftPoly (poleProduct (s.erase a))) := by
    rw [connection_action]
    simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.neg_apply, Function.comp_apply,
      map_neg, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg, Finset.mul_sum, Finset.sum_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [herase_eq a ha, map_mul, hfac_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- End-to-end cyclic form of Theorem 1.1 (at centre `b = 0`): starting from a single
nonzero polynomial row `P` of degree at most `A`, constructing its maximal independent
cyclic prefix `P, DP, ..., D^{r-1}P`, and propagating vanishing along the truncated jet
shows `X^(H+1) ∤ P · w` whenever `H = N A + d C(N, 2) < p`. -/
theorem cyclic_logarithmic_zero_estimate {J : Type*} [Fintype J] [LinearOrder J]
    (s : Finset k) (A_res : k → Matrix J J k) (unitCol : J)
    (tri : ∀ a ∈ s, ∀ i j, j ≤ i → A_res a i j = 0)
    (joint : ∀ c : J → k, (∀ a ∈ s, c ᵥ* A_res a = 0) → ∀ j ≠ unitCol, c j = 0)
    (P : J → Polynomial k) (hP : P ≠ 0) (A : ℕ) (hPA : ∀ j, (P j).natDegree ≤ A)
    (H_lt : Fintype.card J * A + ((insert 0 s).card - 1) * (Fintype.card J).choose 2 < p)
    (w : J → Polynomial k) (hw : w unitCol = 1)
    (jet : ∀ j, X ^ p ∣ poleProduct (insert 0 s) * (w j).derivative -
      (polyConnectionMatrix s A_res *ᵥ w) j) :
    ¬ X ^ (Fintype.card J * A + ((insert 0 s).card - 1) * (Fintype.card J).choose 2 + 1) ∣
      P ⬝ᵥ w := by
  classical
  set N := Fintype.card J
  set d := (insert 0 s).card - 1
  let row : ℕ → J → Polynomial k := fun n => (polyDerivStep s A_res)^[n] P
  let Indep (n : ℕ) : Prop := LinearIndependent K (fun i : Fin n => liftPoly ∘ row i.val)
  have hrow_deg (n : ℕ) : ∀ j, (row n j).natDegree ≤ A + n * d := by
    induction n with
    | zero => simpa [row] using hPA
    | succ n ih =>
      intro j
      have hstep := polyDerivStep_natDegree s A_res (row n) (A + n * d) ih j
      simpa [row, Function.iterate_succ_apply', Nat.succ_mul, add_assoc] using hstep
  have hnot_succ : ¬ Indep (N + 1) := by
    intro hind
    have hle := LinearIndependent.fintype_card_le_finrank hind
    rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Module.finrank_self, mul_one] at hle
    omega
  have hex : ∃ n, ¬ Indep (n + 1) := ⟨N, hnot_succ⟩
  let r := Nat.find hex
  have hr_le : r ≤ N := Nat.find_le hnot_succ
  have hr_not : ¬ Indep (r + 1) := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    apply hr_not
    rw [hr0]
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    by_contra hgi
    apply hP
    funext j
    have hj := congrFun hg j
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply, row,
      Fin.val_zero, Function.iterate_zero, id_eq] at hj
    exact RatFunc.algebraMap_injective k
      (((mul_eq_zero.mp hj).resolve_left hgi).trans (map_zero liftPoly).symm)
  have hr_ind : Indep r := by
    have hlt : r - 1 < r := Nat.sub_lt hr_pos zero_lt_one
    have hnot := Nat.find_min hex hlt
    rw [Nat.sub_add_cancel hr_pos] at hnot
    exact not_not.mp hnot
  have hnext_mem :
      (liftPoly ∘ row r) ∈
        Submodule.span K (Set.range (fun i : Fin r => liftPoly ∘ row i.val)) := by
    by_contra hmem
    apply hr_not
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    rw [Fin.sum_univ_castSucc] at hg
    have hlast : g (Fin.last r) = 0 := by
      by_contra hgl
      apply hmem
      have heq : liftPoly ∘ row r =
          ∑ i : Fin r, (-(g (Fin.last r))⁻¹ * g i.castSucc) • (liftPoly ∘ row i.val) := by
        have h1 : g (Fin.last r) • (liftPoly ∘ row r) =
            -(∑ i : Fin r, g i.castSucc • (liftPoly ∘ row i.val)) :=
          eq_neg_of_add_eq_zero_right hg
        calc
          liftPoly ∘ row r = (g (Fin.last r))⁻¹ • (g (Fin.last r) • (liftPoly ∘ row r)) :=
            (inv_smul_smul₀ hgl _).symm
          _ = (g (Fin.last r))⁻¹ • -(∑ i : Fin r, g i.castSucc • (liftPoly ∘ row i.val)) := by
            rw [h1]
          _ = ∑ i : Fin r, (-(g (Fin.last r))⁻¹ * g i.castSucc) • (liftPoly ∘ row i.val) := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, neg_mul, neg_smul]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hlast, zero_smul, add_zero] at hg
    have hcast := Fintype.linearIndependent_iff.mp hr_ind (fun i : Fin r => g i.castSucc) hg
    intro i
    exact Fin.lastCases hlast hcast i
  let M : Matrix (Fin r) J (Polynomial k) := Matrix.of fun i j => row i.val j
  let degs : Fin r → ℕ := fun i => A + i.val * d
  have hM_rows : (M.map liftPoly).row = fun i : Fin r => liftPoly ∘ row i.val := by
    ext i j; simp [M]
  have hM_ind : LinearIndependent K (M.map liftPoly).row := by
    rw [hM_rows]; exact hr_ind
  have hM_deg : ∀ i j, (M i j).natDegree ≤ degs i := fun i j => hrow_deg i.val j
  have hsum_degs : ∑ i : Fin r, degs i = r * A + d * r.choose 2 := by
    dsimp [degs]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => n) r]
    have htri : ∑ n ∈ Finset.range r, n = r.choose 2 := by
      induction r with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [htri, mul_comm d]
  have hsum_le : ∑ i : Fin r, degs i ≤ N * A + d * N.choose 2 := by
    rw [hsum_degs]
    exact add_le_add (Nat.mul_le_mul_right A hr_le)
      (Nat.mul_le_mul_left d (Nat.choose_le_choose 2 hr_le))
  have hsum_lt : ∑ i : Fin r, degs i < p := hsum_le.trans_lt H_lt
  let δ : K →+ K :=
    { toFun := fun x => liftPoly (poleProduct s) * slope x
      map_zero' := by simp [slope, crossDeriv]
      map_add' := fun x y => by rw [slope_add, mul_add] }
  have hleib : ∀ a b : K, δ (a * b) = δ a * b + a * δ b := by
    intro a b
    dsimp [δ]
    rw [slope_mul]
    ring
  have hgen : ∀ i : Fin r,
      (fun j => δ ((M.map liftPoly) i j) +
        ((M.map liftPoly).row i ᵥ* connectionMatrix s (fun a => -A_res a)) j) ∈
        Submodule.span K (Set.range (M.map liftPoly).row) := by
    intro i
    let factor : K := if (0 : k) ∈ s then 1 else liftPoly X
    have hfac_ne : factor ≠ 0 := by
      by_cases h0 : (0 : k) ∈ s
      · simp [factor, h0]
      · dsimp [factor]
        rw [ite_eq_right h0]
        exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    have hrow_eq :
        (fun j => δ ((M.map liftPoly) i j) +
          ((M.map liftPoly).row i ᵥ* connectionMatrix s (fun a => -A_res a)) j) =
        factor⁻¹ • (liftPoly ∘ row (i.val + 1)) := by
      funext j
      have hstep := liftPoly_polyDerivStep s A_res (row i.val) j
      have hnext : row (i.val + 1) = polyDerivStep s A_res (row i.val) :=
        Function.iterate_succ_apply' _ _ _
      change δ (liftPoly (row i.val j)) +
          ((liftPoly ∘ row i.val) ᵥ* connectionMatrix s (fun a => -A_res a)) j =
        factor⁻¹ * liftPoly (row (i.val + 1) j)
      rw [hnext, hstep]
      dsimp only [δ, factor]
      exact (inv_mul_cancel_left₀ hfac_ne _).symm
    rw [hrow_eq]
    apply Submodule.smul_mem
    rw [hM_rows]
    by_cases hlt : i.val + 1 < r
    · exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, rfl⟩
    · have heq : i.val + 1 = r := by omega
      rw [heq]
      exact hnext_mem
  have hstable := stable_span_of_row_derivatives (M.map liftPoly) δ hleib
    (connectionMatrix s (fun a => -A_res a)) hgen
  have htri_neg : ∀ a ∈ s, ∀ i j, j ≤ i → (-A_res a) i j = 0 := by
    intro a ha i j hij; simp [tri a ha i j hij]
  have hjoint_neg : ∀ c : J → k, (∀ a ∈ s, c ᵥ* (-A_res a) = 0) → ∀ j ≠ unitCol, c j = 0 := by
    intro c hc
    exact joint c fun a ha => by
      have h := hc a ha
      rw [Matrix.vecMul_neg, neg_eq_zero] at h
      exact h
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  obtain ⟨i₀, hi₀⟩ := logarithmic_nonvanishing s (fun a => -A_res a) unitCol
    htri_neg hjoint_neg M degs hM_ind hM_deg hsum_lt hstable w hw
  intro hdiv
  apply hi₀
  set m := (∑ j : Fin r, degs j) + 1
  have hm_le_H : m ≤ N * A + d * N.choose 2 + 1 := Nat.succ_le_succ hsum_le
  have hm_le_p : m ≤ p := hsum_lt
  have hdiv_m : X ^ m ∣ P ⬝ᵥ w := (pow_dvd_pow X hm_le_H).trans hdiv
  have hT_split : poleProduct (insert 0 s) = X * poleProduct ((insert 0 s).erase 0) := by
    have h := (Finset.mul_prod_erase (insert (0 : k) s) (fun a => X - C a)
      (Finset.mem_insert_self 0 s)).symm
    change poleProduct (insert 0 s) = (X - C 0) * poleProduct ((insert 0 s).erase 0) at h
    simpa only [map_zero, sub_zero] using h
  have hjet_m (j : J) : X ^ m ∣ X * poleProduct ((insert 0 s).erase 0) * (w j).derivative -
      (polyConnectionMatrix s A_res *ᵥ w) j := by
    rw [← hT_split]
    exact (pow_dvd_pow X hm_le_p).trans (jet j)
  have hprop (n : ℕ) : X ^ m ∣ row n ⬝ᵥ w := by
    induction n with
    | zero => simpa [row] using hdiv_m
    | succ n ih =>
      have hnext : row (n + 1) = polyDerivStep s A_res (row n) :=
        Function.iterate_succ_apply' _ _ _
      rw [hnext]
      have hpres := jet_derivative_preserves m (poleProduct ((insert 0 s).erase 0))
        (polyConnectionMatrix s A_res) (row n) w hjet_m ih
      unfold polyDerivStep
      rw [hT_split]
      exact hpres
  exact hprop i₀.val

/-- Connection matrix with pole product `T = ∏_{a ∈ insert b s} (X - a)` at an arbitrary
centre `b : k`. -/
@[expose] noncomputable def polyConnectionMatrixAt {J : Type*} [Fintype J]
    (b : k) (s : Finset k) (A_res : k → Matrix J J k) : Matrix J J (Polynomial k) :=
  ∑ a ∈ s, poleProduct ((insert b s).erase a) • (A_res a).map C

private lemma comp_X_add_C_sub_C (b a : k) :
    (X - C a).comp (X + C b) = X - C (a - b) := by
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
  ring

private lemma comp_X_add_C_poleProduct (b : k) (t : Finset k) :
    (poleProduct t).comp (X + C b) = poleProduct (t.image (· - b)) := by
  classical
  have hinj : Function.Injective (fun a : k => a - b) := sub_left_injective
  simp only [poleProduct]
  rw [Polynomial.prod_comp, Finset.prod_image (fun x _ y _ h => hinj h)]
  exact Finset.prod_congr rfl fun a _ => comp_X_add_C_sub_C b a

private lemma comp_X_add_C_derivative (b : k) (f : Polynomial k) :
    (f.comp (X + C b)).derivative = f.derivative.comp (X + C b) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul]

private lemma comp_X_add_C_natDegree (b : k) (f : Polynomial k) :
    (f.comp (X + C b)).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private lemma comp_X_add_C_inj (b : k) :
    Function.Injective (fun f : Polynomial k => f.comp (X + C b)) := by
  intro f g h
  have h' := congrArg (fun q => q.comp (X + C (-b))) h
  simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    ← map_add] using h'

/-- End-to-end cyclic form of Theorem 1.1 at an arbitrary centre `b : k`:
starting from any nonzero polynomial row `P` of degree at most `A` and a truncated
logarithmic jet `w` modulo `(X - b)^p` with `w unitCol = 1`, we have
`(X - b)^(H + 1) ∤ P · w` whenever `H = N A + d C(N, 2) < p` with
`d = (insert b s).card - 1`. -/
theorem cyclic_logarithmic_zero_estimate_at_center {J : Type*} [Fintype J] [LinearOrder J]
    (b : k) (s : Finset k) (A_res : k → Matrix J J k) (unitCol : J)
    (tri : ∀ a ∈ s, ∀ i j, j ≤ i → A_res a i j = 0)
    (joint : ∀ c : J → k, (∀ a ∈ s, c ᵥ* A_res a = 0) → ∀ j ≠ unitCol, c j = 0)
    (P : J → Polynomial k) (hP : P ≠ 0) (A : ℕ) (hPA : ∀ j, (P j).natDegree ≤ A)
    (H_lt : Fintype.card J * A + ((insert b s).card - 1) * (Fintype.card J).choose 2 < p)
    (w : J → Polynomial k) (hw : w unitCol = 1)
    (jet : ∀ j, (X - C b) ^ p ∣ poleProduct (insert b s) * (w j).derivative -
      (polyConnectionMatrixAt b s A_res *ᵥ w) j) :
    ¬ (X - C b) ^ (Fintype.card J * A + ((insert b s).card - 1) * (Fintype.card J).choose 2 + 1) ∣
      P ⬝ᵥ w := by
  classical
  let s' : Finset k := s.image (· - b)
  let A_res' : k → Matrix J J k := fun c => A_res (c + b)
  let shift : Polynomial k →+* Polynomial k := Polynomial.compRingHom (X + C b)
  have hshift_apply (f : Polynomial k) : shift f = f.comp (X + C b) := rfl
  have hinj : Function.Injective (fun a : k => a - b) := sub_left_injective
  have hins : insert (0 : k) s' = (insert b s).image (· - b) := by
    simp [s', Finset.image_insert]
  have hcard : (insert (0 : k) s').card = (insert b s).card := by
    rw [hins, Finset.card_image_of_injective _ hinj]
  have htri' : ∀ c ∈ s', ∀ i j, j ≤ i → A_res' c i j = 0 := by
    intro c hc i j hij
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    simpa [A_res'] using tri a ha i j hij
  have hjoint' : ∀ c : J → k, (∀ a ∈ s', c ᵥ* A_res' a = 0) → ∀ j ≠ unitCol, c j = 0 := by
    intro c hc
    exact joint c fun a ha => by
      have ha' : a - b ∈ s' := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      simpa [A_res'] using hc (a - b) ha'
  let P' : J → Polynomial k := fun j => shift (P j)
  let w' : J → Polynomial k := fun j => shift (w j)
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    funext j
    have hj := congrFun h0 j
    exact comp_X_add_C_inj b (hj.trans (map_zero shift).symm)
  have hPA' : ∀ j, (P' j).natDegree ≤ A := fun j => by
    dsimp [P']; rw [hshift_apply, comp_X_add_C_natDegree]; exact hPA j
  have hw' : w' unitCol = 1 := by simp [w', hw]
  have hH_lt' :
      Fintype.card J * A + ((insert (0 : k) s').card - 1) * (Fintype.card J).choose 2 < p := by
    rwa [hcard]
  have hconn (j : J) :
      shift ((polyConnectionMatrixAt b s A_res *ᵥ w) j) =
        (polyConnectionMatrix s' A_res' *ᵥ w') j := by
    simp only [polyConnectionMatrixAt, polyConnectionMatrix, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have herase : ((insert b s).erase a).image (· - b) = (insert (0 : k) s').erase (a - b) := by
      rw [hins, Finset.image_erase hinj]
    have hpp : shift (poleProduct ((insert b s).erase a)) =
        poleProduct ((insert (0 : k) s').erase (a - b)) := by
      rw [hshift_apply, comp_X_add_C_poleProduct, herase]
    have hC : shift (C (A_res a j i)) = C (A_res' (a - b) j i) := by
      simp [A_res', hshift_apply]
    rw [hpp, hC]
  have hjet' (j : J) : X ^ p ∣ poleProduct (insert 0 s') * (w' j).derivative -
      (polyConnectionMatrix s' A_res' *ᵥ w') j := by
    obtain ⟨q, hq⟩ := jet j
    refine ⟨shift q, ?_⟩
    have hq' := congrArg shift hq
    rw [map_sub, map_mul, map_mul, map_pow, hconn j] at hq'
    have hXb : shift (X - C b) = X := by
      rw [hshift_apply, comp_X_add_C_sub_C, sub_self, map_zero, sub_zero]
    have hT : shift (poleProduct (insert b s)) = poleProduct (insert 0 s') := by
      rw [hshift_apply, comp_X_add_C_poleProduct, ← hins]
    have hdw : shift (w j).derivative = (w' j).derivative := by
      dsimp [w']; rw [hshift_apply, ← comp_X_add_C_derivative, hshift_apply]
    rwa [hXb, hT, hdw] at hq'
  have hres := cyclic_logarithmic_zero_estimate s' A_res' unitCol htri' hjoint' P' hP' A hPA'
    hH_lt' w' hw' hjet'
  intro hdiv
  apply hres
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨shift q, ?_⟩
  have hq' := congrArg shift hq
  have hdot : shift (P ⬝ᵥ w) = P' ⬝ᵥ w' := by
    simp [dotProduct, P', w', map_sum, map_mul]
  have hXb : shift (X - C b) = X := by
    rw [hshift_apply, comp_X_add_C_sub_C, sub_self, map_zero, sub_zero]
  rw [hdot, map_mul, map_pow, hXb, ← hcard] at hq'
  exact hq'

end ChabautyKimDiscs.LogarithmicZeroEstimate
