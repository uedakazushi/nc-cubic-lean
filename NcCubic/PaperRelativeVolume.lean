/- Tensor of the ordered three-dimensional blocks and the normal-form
criterion for the cubic in each frame. -/
module
public import NcCubic.PaperRelativeSubstitution

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations Geometry.KoszulCoordinates

variable {N k m : ℕ} (e : Fin N ≃ BlockIndex k m) (b : Frame N k m)
  {A B : Type} [CommRing A] [CommRing B]

def pivot (s : Fin k) (i : Fin 3) : Fin N := e.symm (.inl (s,i))

def active (M : Square N A) (s : Fin k) : Fermat.Frame N A :=
  fun i j => M j (pivot e s i)

def volume (M : Square N A) : Exterior N A :=
  ∑ s, exteriorPower.ιMulti A 3 (active e M s)

theorem volume_coefficient (M : Square N A) (i : Fermat.Triple N) :
    coefficient i (volume e M) = ∑ s, Fermat.plucker (active e M s) i := by
  rw [volume,map_sum]
  exact Finset.sum_congr rfl fun _ _ => coefficient_ιMulti _ _

theorem volume_base (M : Square N A) (f : A →+* B) :
    tensorBase f (volume e M) = volume e (f.mapMatrix M) := by
  apply ordered_injective
  rw [ordered_base]
  funext i j k
  simp only [ordered,specialize,volume_coefficient,map_sum,Fermat.map_plucker]
  rfl

def exteriorCoordinate (i : Fermat.Triple N) : Ambient N :=
  map C (Fermat.u i)

theorem evaluate_exteriorCoordinate [Algebra ℂ A] (F : Form N A) (P : Exterior N A)
    (i : Fermat.Triple N) :
    evaluate F P (exteriorCoordinate i) = coefficient i P := by
  let x := (evaluate F P).comp (mapAlgHom (Algebra.ofId ℂ (CoefficientRing N)) :
    Fermat.Param N →ₐ[ℂ] Ambient N)
  have hx : parametersEquiv N ℂ A x = P := by
    apply (parametersEquiv N ℂ A).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MvPolynomial.algHom_ext
    intro s
    rw [show x (X s) = evaluate F P (X s) by
      simp [x],evaluate_X]
    simp [parametersEquiv]
  exact (Fermat.u_eval x i).trans (congrArg (coefficient i) hx)

theorem volume_columns (s : Fin k) (i : Fin 3) :
    active e (columns e b) s i = b (.inl (s,i)) := by
  funext j
  simp [active,pivot,columns]

theorem volume_iff (P : Exterior N ℂ) :
    P = volume e (columns e b) ↔ HasBlockTrivector (exteriorTrivectorEquiv N P) b := by
  rw [hasBlockTrivector_iff_exterior,LinearEquiv.symm_apply_apply,volume]
  simp_rw [show active e (columns e b) = fun s i => b (.inl (s,i)) by
    funext s i; exact volume_columns e b s i]

theorem exists_normal {F : CubicPolynomial N}
    (hF : F.IsHomogeneous 3) (hs : HasIsolatedGradientZero F)
    {P : Exterior N ℂ} (h : poisson F P) (hne : P ≠ 0) :
    ∃ k m, 1 ≤ k ∧ N = 3*k + m ∧
      ∃ b : Frame N k m, HasBlockTrivector (exteriorTrivectorEquiv N P) b := by
  let T := exteriorTrivectorEquiv N P
  have ht : T ≠ 0 := (map_ne_zero_iff _ (exteriorTrivectorEquiv N).injective).mpr hne
  have hf := CubicJacobi.compatibleForms_basepoint_free_of_jacobi F T hF hs h
  obtain ⟨k,m,b,hb⟩ := TrivectorBlocks.has_block_trivector_of_basepoint_free T hf
  exact ⟨k,m,block_count_positive T ht b hb,block_basis_dimension b,b,hb⟩

theorem poisson_volume_iff (hk : 1 ≤ k) {F : CubicPolynomial N}
    (hF : F.IsHomogeneous 3) (hs : HasIsolatedGradientZero F) :
    poisson F (volume e (columns e b)) ↔
      ∃ p, substitute e (columns e b) (pack k m p) = F := by
  rw [substitute_iff,pack_range hk]
  have hb := (volume_iff e b _).mp rfl
  constructor
  · intro h
    have hh := (CubicJacobi.jacobi_iff_hessians_compatible F _ hF hs).mp h
    exact BlockHessian.polynomial_decomposition_in_basis hF _ hk b hb hh
  · rintro ⟨f,hf,he⟩
    exact normalForm_satisfiesJacobi F _
      ⟨k,m,hk,block_basis_dimension b,b,f,hf,hb,he⟩

end NcCubic.Paper.Relative
