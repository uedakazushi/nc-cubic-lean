/- Ordered products of pairs over a commutative ring.
The permutation sum has the normalization used by Bondal.power. -/
module
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal.Exterior
open ExteriorAlgebra Equiv

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {j : ℕ}

abbrev Slot (j : ℕ) := Fin j × Bool

def order (j : ℕ) : Fin (j*2) ≃ Slot j :=
  finProdFinEquiv.symm.trans (.prodCongr (.refl _) finTwoEquiv)

def wedge (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (j : ℕ) :
    M [⋀^Slot j]→ₗ[R] ExteriorAlgebra R M :=
  AlternatingMap.domDomCongr (order j) (ιMulti R (j*2))

theorem wedge_eq (v : Slot j → M) :
    wedge R j v = (List.ofFn fun i => ι R (v (i,false)) * ι R (v (i,true))).prod := by
  rw [wedge, AlternatingMap.domDomCongr_apply, ιMulti_apply, List.ofFn_mul,
    List.prod_flatten, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  have he (l : Fin 2) (h : i.val * 2 + l.val < j * 2) :
      (⟨i.val * 2 + l.val,h⟩ : Fin (j*2)) = finProdFinEquiv (i,l) := by
    apply Fin.ext
    change i.val * 2 + l.val = l.val + 2 * i.val
    ac_rfl
  have h (l : Fin 2) (hl : i.val * 2 + l.val < j * 2) :
      order j ⟨i.val * 2 + l.val,hl⟩ = (i,finTwoEquiv l) := by
    rw [he,order,trans_apply,Equiv.symm_apply_apply]
    rfl
  simp only [Function.comp_apply, h, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

/-- The ordered product of n copies of a finite sum. No commutation
in the target algebra is used. -/
theorem pow_expand {B : Type*} [Semiring B] [Fintype A] (p : A → B) (n : ℕ) :
    (∑ a, p a)^n = ∑ f : Fin n → A, (List.ofFn (fun i => p (f i))).prod := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul,
      ← (Fin.consEquiv fun _ : Fin (n+1) => A).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp [Fin.consEquiv, List.ofFn_succ]

theorem ordered_smul {B : Type*} [Ring B] [Algebra R B] (c : Fin j → R) (b : Fin j → B) :
    (List.ofFn fun i => c i • b i).prod =
      (∏ i, c i) • (List.ofFn b).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i => c i.succ) (fun i => b i.succ), smul_mul_assoc, mul_smul_comm, mul_smul]

def coeff (p : A → A → R) (v : Slot j → A) : R :=
  ∏ i, p (v (i,false)) (v (i,true))

def pf (p : A → A → R) (v : Slot j → A) : R :=
  ∑ σ : Perm (Slot j), (Perm.sign σ : ℤ) • coeff p (v ∘ σ)

def expand [Fintype A] (p : A → A → R) (e : A → M) : ExteriorAlgebra R M :=
  ∑ a, ∑ b, p a b • (ι R (e a) * ι R (e b))

theorem expand_pow [Fintype A] (p : A → A → R) (e : A → M) (j : ℕ) :
    expand p e ^ j = ∑ v : Slot j → A, coeff p v • wedge R j (e ∘ v) := by
  classical
  let c := (Equiv.curry (Fin j) Bool A).trans
    (Equiv.piCongrRight fun _ => boolArrowEquivProd A)
  let P (u : A × A) := p u.1 u.2 • (ι R (e u.1) * ι R (e u.2))
  have h : expand p e = ∑ u, P u := (Fintype.sum_prod_type P).symm
  rw [h, pow_expand, ← c.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [wedge_eq]
  change (List.ofFn fun i => (p (v (i,false)) (v (i,true))) •
    (ι R (e (v (i,false))) * ι R (e (v (i,true))))).prod = _
  exact ordered_smul (fun i => p (v (i,false)) (v (i,true)))
    (fun i => ι R (e (v (i,false))) * ι R (e (v (i,true))))

/-- Summing a second alternation over the coordinate tuples introduces
one copy of the power for every permutation of the slots. -/
theorem pf_sum [Fintype A] (p : A → A → R) (e : A → M) (j : ℕ) :
    ∑ v : Slot j → A, pf p v • wedge R j (e ∘ v) =
      Fintype.card (Perm (Slot j)) • (expand p e ^ j) := by
  classical
  simp only [pf, Finset.sum_smul]
  rw [Finset.sum_comm, expand_pow]
  let g (v : Slot j → A) := coeff p v • wedge R j (e ∘ v)
  have h (σ : Perm (Slot j)) (v : Slot j → A) :
      ((Perm.sign σ : ℤ) • coeff p (v ∘ σ)) • wedge R j (e ∘ v) = g (v ∘ σ) := by
    change _ = _ • wedge R j ((e ∘ v) ∘ σ)
    rw [AlternatingMap.map_perm, Units.smul_def, smul_assoc, smul_comm]
  simp only [h]
  have he (σ : Perm (Slot j)) :
      ∑ v : Slot j → A, g (v ∘ σ) = ∑ v, g v :=
    (σ.symm.arrowCongr (Equiv.refl A)).sum_comp g
  simp only [he, Finset.sum_const, Finset.card_univ]
  rfl


/-- In an expansion in exactly 2j vectors only their permutations contribute. -/
theorem expand_exact (p : Slot j → Slot j → R) (e : Slot j → M) :
    expand p e ^ j = pf p id • wedge R j e := by
  classical
  rw [expand_pow, pf, Finset.sum_smul]
  symm
  apply Fintype.sum_of_injective (fun σ : Perm (Slot j) => (σ : Slot j → Slot j))
    (fun σ τ h => Equiv.ext (congrFun h))
  · intro v hv
    have h : ¬Function.Injective (e ∘ v) := by
      intro hi
      exact hv ⟨Equiv.ofBijective v ((show Function.Injective v from hi.of_comp).bijective_of_finite),rfl⟩
    rw [AlternatingMap.map_eq_zero_of_not_injective _ _ h,smul_zero]
  · intro σ
    rw [AlternatingMap.map_perm, Units.smul_def, smul_assoc, smul_comm]
    rfl

def vol (R : Type*) [CommRing R] (j : ℕ) :
    ExteriorAlgebra R (Slot j → R) →ₗ[R] R :=
  let A := AlternatingMap.domDomCongr (order j).symm
    (Matrix.detRowAlternating : (Slot j → R) [⋀^Slot j]→ₗ[R] R)
  liftAlternating fun i => if h : j*2 = i then h ▸ A else 0

theorem vol_wedge (v : Slot j → Slot j → R) :
    vol R j (wedge R j v) = Matrix.det (Matrix.of v) := by
  rw [wedge,AlternatingMap.domDomCongr_apply]
  unfold vol
  rw [liftAlternating_apply_ιMulti]
  simp [AlternatingMap.domDomCongr_apply, Function.comp_def, Matrix.det]
  rfl

theorem pf_id_zero (p : Slot j → Slot j → R)
    (h : expand p (fun i => Pi.single i (1:R)) ^ j = 0) :
    pf p id = 0 := by
  have he : Matrix.of (fun i : Slot j => Pi.single i (1:R)) = (1 : Matrix (Slot j) (Slot j) R) := by
    ext i l
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [expand_exact] at h
  have hv := congrArg (vol R j) h
  rw [map_smul,map_zero,vol_wedge,he, Matrix.det_one,smul_eq_mul,mul_one] at hv
  exact hv

end NcCubic.Paper.Bondal.Exterior
