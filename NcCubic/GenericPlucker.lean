/- The reduced Plücker image: its ideal is the kernel of substitution
of the maximal minors of the universal three-row matrix.  Cramer's
cubics prove homogeneity and classify the points over every field. -/
module
public import NcCubic.PaperFermatClosed
public import NcCubic.JoinProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open MvPolynomial AlgebraicGeometry Fermat
open JacobiEquations (Variables parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : ℕ}

def pluckerMap (N : ℕ) : Param N →ₐ[ℂ] FrameAlgebra N := volume (genericFrame N)
def kernel (N : ℕ) : Ideal (Param N) := RingHom.ker (pluckerMap N).toRingHom
instance : (kernel N).IsPrime := RingHom.ker_isPrime _

theorem specialize {R : Type*} [CommRing R] [Algebra ℂ R] (v : Frame N R) :
    (aeval (Function.uncurry v)).comp (pluckerMap N) = volume v := by
  apply Fermat.algHom_ext
  intro i
  rw [AlgHom.comp_apply,pluckerMap,volume_u,volume_u]
  change (aeval (Function.uncurry v)).toRingHom _ = _
  rw [map_plucker]
  simp [genericFrame]

theorem kernel_le {R : Type*} [CommRing R] [Algebra ℂ R] (v : Frame N R) :
    kernel N ≤ RingHom.ker (volume v).toRingHom := by
  intro p hp
  change pluckerMap N p = 0 at hp
  change volume v p = 0
  rw [← specialize,AlgHom.comp_apply,hp,map_zero]

theorem relation_mem (i j : Triple N) : relation i j ∈ kernel N := by
  change pluckerMap N _ = 0
  rw [relation_eval]
  simp only [pluckerMap,volume_u,cramer_plucker,sub_self]

theorem of_cramer {K : Type*} [Field K] [Algebra ℂ K] (x : Param N →ₐ[ℂ] K)
    (h : ∀ i j, x (relation i j) = 0) : ∃ v : Frame N K, x = volume v := by
  by_cases he : ∃ i, x (u i) ≠ 0
  · obtain ⟨i,hi⟩ := he
    exact ⟨patch x i, Fermat.algHom_ext fun j => by
      rw [volume_u,patch_plucker x i j hi (h i j)]⟩
  · push Not at he
    exact ⟨0, Fermat.algHom_ext fun j => by
      rw [he,volume_u,plucker_zero_column _ _ 0 (fun _ => rfl)]⟩

theorem field_points {K : Type*} [Field K] [Algebra ℂ K] (x : Param N →ₐ[ℂ] K) :
    kernel N ≤ RingHom.ker x.toRingHom ↔
      ∃ v : Frame N K, parametersEquiv N ℂ K x = exteriorPower.ιMulti K 3 v := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := of_cramer x (fun i j => h (relation_mem i j))
    exact ⟨v, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨v,hv⟩
    have he : x = volume v := (Equiv.eq_symm_apply _).mpr hv
    exact he.symm ▸ kernel_le v

theorem kernel_eq (N : ℕ) :
    kernel N = (Ideal.span (Set.range (Function.uncurry (relation (N := N))))).radical := by
  apply le_antisymm
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),zeroLocus_span]
    intro p hp
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    obtain ⟨v,hv⟩ := of_cramer (aeval x) (fun i j => hx _ (Set.mem_range_self (i,j)))
    rw [hv]
    exact kernel_le v hp
  · have hk : (kernel N).IsPrime := inferInstance
    rw [← hk.radical]
    apply Ideal.radical_mono
    rw [Ideal.span_le,Set.range_subset_iff]
    exact fun i => relation_mem _ _

theorem u_linear (i : Triple N) : (u i).IsHomogeneous 1 := by
  rw [u_eq]
  exact IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

theorem cubic_relation (i j : Triple N) : (relation i j).IsHomogeneous 3 := by
  unfold relation
  refine IsHomogeneous.sub ?_ (((u_linear _).pow 2).mul (u_linear _))
  rw [plucker,Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have h (a b c : Triple N) : (u a * u b * u c).IsHomogeneous 3 :=
    ((u_linear _).mul (u_linear _)).mul (u_linear _)
  exact (((((h _ _ _).sub (h _ _ _)).sub (h _ _ _)).add (h _ _ _)).add (h _ _ _)).sub (h _ _ _)

def grassmann (N : ℕ) : Join.GrIdeal (Variables N) where
  toSubmodule := kernel N
  is_homogeneous' := by
    change (kernel N).IsHomogeneous _
    rw [kernel_eq]
    apply Ideal.IsHomogeneous.radical
    apply Ideal.homogeneous_span
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨3,(mem_homogeneousSubmodule 3 _).mpr (cubic_relation i j)⟩

instance : (grassmann N).toIdeal.IsPrime := inferInstanceAs (kernel N).IsPrime

end NcCubic.Paper.Generic
