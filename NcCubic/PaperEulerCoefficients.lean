/- Linear and quadratic fields on the affine space in the Euler quotient. -/
module
public import NcCubic.Divergence
public import NcCubic.Geometry.PairCoefficients
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public noncomputable section
namespace NcCubic.Paper.Euler
open MvPolynomial Geometry
open scoped TensorProduct
set_option maxHeartbeats 800000

abbrev Forms (N d : ℕ) := homogeneousSubmodule (Fin N) ℂ d
abbrev LinearFields (N : ℕ) := (Forms N 1) ⊗[ℂ] (CoordinateSpace N)
abbrev QuadraticFields (N : ℕ) := (Forms N 2) ⊗[ℂ] (⋀[ℂ]^2 (CoordinateSpace N))
abbrev Pairs (N : ℕ) := Set.powersetCard (Fin N) 2

/-- The linear coefficients of a section of the positive Euler bundle. -/
def vectorCoordinates (N : ℕ) :
    LinearFields N ≃ₗ[ℂ] (Fin N → Forms N 1) :=
  TensorProduct.piScalarRight ℂ ℂ (Forms N 1) (Fin N)

/-- Coordinates in the increasing elementary wedges. -/
def bivectorCoordinates (N : ℕ) :
    QuadraticFields N ≃ₗ[ℂ] (Pairs N → Forms N 2) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ (Forms N 2))
    ((Pi.basisFun ℂ (Fin N)).exteriorPower 2).equivFun).trans
    (TensorProduct.piScalarRight ℂ ℂ (Forms N 2) (Pairs N))

variable {N : ℕ}

def slot (s : Pairs N) := Set.powersetCard.ofFinEmbEquiv.symm s

def entry (B : QuadraticFields N) : Fin N → Fin N → CubicPolynomial N :=
  pairCoefficients (fun s a => slot (N := N) s a)
    (fun s => (bivectorCoordinates N B s).val)

theorem entry_skew (B : QuadraticFields N) (i j : Fin N) :
    entry B j i = -entry B i j := pairCoefficients_skew _ _ i j

theorem entry_degree (B : QuadraticFields N) (i j : Fin N) :
    (entry B i j).IsHomogeneous 2 :=
  pairCoefficients_homogeneous _ _ 2 (fun s => (bivectorCoordinates N B s).property) i j

theorem entry_ordered (B : QuadraticFields N) (s : Pairs N) :
    entry B (slot s 0) (slot s 1) = (bivectorCoordinates N B s).val := by
  have hlt (t : Pairs N) : slot t 0 < slot t 1 := (slot t).strictMono (by decide)
  have hrev (t : Pairs N) : ¬ (slot s 0 = slot t 1 ∧ slot s 1 = slot t 0) := by
    rintro ⟨h₁, h₂⟩
    have h := hlt s
    rw [h₁, h₂] at h
    exact (hlt t).not_gt h
  unfold entry pairCoefficients
  rw [Finset.sum_eq_single s]
  · simp only [and_self, ite_true, ite_eq_right (hrev s), sub_zero]
  · intro t _ hne
    have hdiff : ¬ (slot s 0 = slot t 0 ∧ slot s 1 = slot t 1) := by
      rintro ⟨h₀, h₁⟩
      apply hne
      apply Set.powersetCard.ofFinEmbEquiv.symm.injective
      ext j : 1
      fin_cases j
      · exact h₀.symm
      · exact h₁.symm
    rw [ite_eq_right hdiff, ite_eq_right (hrev t), sub_zero]
  · simp

theorem entry_ext {B D : QuadraticFields N} (h : ∀ i j, entry B i j = entry D i j) : B = D := by
  apply (bivectorCoordinates N).injective
  funext s
  apply Subtype.ext
  rw [← entry_ordered, ← entry_ordered, h]

/-- Every skew array is determined by its increasing pairs, including the
diagonal where characteristic zero is used. -/
theorem entry_eq_of_ordered (B : QuadraticFields N)
    (q : Fin N → Fin N → CubicPolynomial N) (hs : ∀ i j, q j i = -q i j)
    (h : ∀ s : Pairs N, (bivectorCoordinates N B s).val = q (slot s 0) (slot s 1))
    (i j : Fin N) : entry B i j = q i j := by
  have hlt {u v : Fin N} (huv : u < v) : entry B u v = q u v := by
    let f : Fin 2 → Fin N := ![u,v]
    have hf : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t
      fin_cases t
      exact huv
    let e := OrderEmbedding.ofStrictMono f hf
    let s : Pairs N := Set.powersetCard.ofFinEmbEquiv e
    have he : slot s = e := Equiv.symm_apply_apply _ e
    have hr := (entry_ordered B s).trans (h s)
    rw [he] at hr
    exact hr
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij
  · rw [CharZero.eq_neg_self_iff.mp (entry_skew B i i), CharZero.eq_neg_self_iff.mp (hs i i)]
  · rw [entry_skew B j i, hlt hji, hs j i]

theorem entry_add (B D : QuadraticFields N) (i j : Fin N) :
    entry (B+D) i j = entry B i j + entry D i j := by
  apply entry_eq_of_ordered (B+D) (fun i j => entry B i j + entry D i j)
  · intro i j
    rw [entry_skew B i j, entry_skew D i j, neg_add]
  · intro s
    rw [map_add, entry_ordered, entry_ordered]
    rfl

theorem entry_smul (B : QuadraticFields N) (c : ℂ) (i j : Fin N) :
    entry (c • B) i j = C c * entry B i j := by
  apply entry_eq_of_ordered (c • B) (fun i j => C c * entry B i j)
  · intro i j
    rw [entry_skew B i j, mul_neg]
  · intro s
    rw [map_smul, entry_ordered, ← smul_eq_C_mul]
    rfl

theorem wedge_degree (v : LinearFields N) (i j : Fin N) :
    (eulerWedge1 (fun l => (vectorCoordinates N v l).val) i j).IsHomogeneous 2 := by
  have hd (l : Fin N) : IsHomogeneous (vectorCoordinates N v l).val 1 :=
    (vectorCoordinates N v l).property
  exact ((isHomogeneous_X ℂ i).mul (hd j)).sub ((isHomogeneous_X ℂ j).mul (hd i))

/-- The genuine linear map Z ↦ E ∧ Z, with tensor products on both sides. -/
def wedge (N : ℕ) : LinearFields N →ₗ[ℂ] QuadraticFields N where
  toFun v := (bivectorCoordinates N).symm (fun s =>
    ⟨eulerWedge1 (fun i => (vectorCoordinates N v i).val) (slot s 0) (slot s 1),
      wedge_degree v (slot s 0) (slot s 1)⟩)
  map_add' v w := by
    apply (bivectorCoordinates N).injective
    rw [map_add (bivectorCoordinates N), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    funext s
    apply Subtype.ext
    simp only [eulerWedge1, map_add, Pi.add_apply, Submodule.coe_add]
    ring
  map_smul' c v := by
    apply (bivectorCoordinates N).injective
    rw [map_smul (bivectorCoordinates N), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext s
    apply Subtype.ext
    simp only [eulerWedge1, map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower,
      smul_eq_C_mul, RingHom.id_apply]
    ring

theorem entry_wedge (v : LinearFields N) (i j : Fin N) :
    entry (wedge N v) i j = eulerWedge1 (fun l => (vectorCoordinates N v l).val) i j := by
  apply entry_eq_of_ordered (wedge N v)
    (eulerWedge1 (fun l => (vectorCoordinates N v l).val))
  · intro i j
    exact (neg_sub _ _).symm
  · intro s
    simp only [wedge, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]

/-- A skew homogeneous quadratic array has a tensor representative. -/
theorem exists_of_array (q : Fin N → Fin N → CubicPolynomial N)
    (hd : ∀ i j, (q i j).IsHomogeneous 2) (hs : ∀ i j, q j i = -q i j) :
    ∃ B : QuadraticFields N, entry B = q := by
  let c : Pairs N → Forms N 2 := fun s => ⟨q (slot s 0) (slot s 1), hd _ _⟩
  refine ⟨(bivectorCoordinates N).symm c, ?_⟩
  funext i j
  apply entry_eq_of_ordered _ _ hs
  intro s
  rw [LinearEquiv.apply_symm_apply]

/-- On a quadratic bivector killed by E ∧ -, divergence divided by N
supplies the linear field whose Euler wedge is the original bivector. -/
theorem mem_wedge_iff (hN : 0 < N) (B : QuadraticFields N) :
    B ∈ (wedge N).range ↔ ∀ i j k, eulerWedge2 (entry B) i j k = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i j k
    simp only [eulerWedge2, entry_wedge, eulerWedge1]
    ring
  intro hz
  have hδ (i j : Fin N) : (N : CubicPolynomial N) * entry B i j =
      eulerWedge1 (divergence2 (entry B)) i j := by
    have h := divergence3_eulerWedge2 (entry B) (entry_skew B) (entry_degree B) i j
    simp only [divergence3, hz, map_zero, Finset.sum_const_zero, nsmul_eq_mul] at h
    exact sub_eq_zero.mp h.symm
  let c := C ((N : ℂ)⁻¹) (σ := Fin N)
  have hc : c * (N : CubicPolynomial N) = 1 := by
    change C ((N : ℂ)⁻¹) * C (N : ℂ) = 1
    rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), map_one]
  have hd (i : Fin N) : (c * divergence2 (entry B) i).IsHomogeneous 1 := by
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro a _
    exact (entry_degree B a i).pderiv
  let v : Fin N → Forms N 1 := fun i => ⟨_, hd i⟩
  refine ⟨(vectorCoordinates N).symm v, entry_ext ?_⟩
  intro i j
  rw [entry_wedge, LinearEquiv.apply_symm_apply]
  calc
    _ = c * eulerWedge1 (divergence2 (entry B)) i j := by
      simp only [eulerWedge1, v]
      ring
    _ = entry B i j := by rw [← hδ, ← mul_assoc, hc, one_mul]

/-- The normalization on simple tensors fixes the sign of every wedge
coefficient, without a hidden factor of two. -/
theorem entry_tmul (p : Forms N 2) (v : Fin 2 → CoordinateSpace N) (i j : Fin N) :
    entry (p ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ 2 v) i j =
      (v 0 i * v 1 j - v 0 j * v 1 i) • p.val := by
  apply entry_eq_of_ordered _ (fun i j => (v 0 i * v 1 j - v 0 j * v 1 i) • p.val)
  · intro a b
    rw [← neg_smul, neg_sub]
  · intro s
    simp only [bivectorCoordinates, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Module.Basis.equivFun_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two, Matrix.of_apply,
      LinearEquiv.refl_apply, Submodule.coe_smul_of_tower]
    simp [slot]

theorem vectorCoordinates_tmul (p : Forms N 1) (v : CoordinateSpace N) (i : Fin N) :
    (vectorCoordinates N (p ⊗ₜ[ℂ] v) i).val = v i • p.val := by
  simp only [vectorCoordinates, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Submodule.coe_smul_of_tower]

end NcCubic.Paper.Euler
