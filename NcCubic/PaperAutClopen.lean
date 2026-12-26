/- For a finite set, assignments on complex points with closed fibres
give points of the constant finite scheme. The orthogonal idempotents
live in the original algebra, even in the presence of nilpotents. -/
module
public import NcCubic.PaperAutConstant
public import Mathlib.RingTheory.Idempotents

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Constant
open AlgebraicGeometry CategoryTheory
open CommRingCat (ofHom)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {A G : Type} [CommRing A] [Algebra ℂ A]

abbrev complexPoint (e : A →ₐ[ℂ] ℂ) : PrimeSpectrum A :=
  Spec.map (ofHom e.toRingHom) (IsLocalRing.closedPoint ℂ)

theorem complexPoint_mem (e : A →ₐ[ℂ] ℂ) (a : A) :
    complexPoint e ∈ PrimeSpectrum.basicOpen a ↔ e a ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen]
  change e a ∉ (IsLocalRing.closedPoint ℂ).asIdeal ↔ _
  rw [show (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ from
    congrArg PrimeSpectrum.asIdeal (Subsingleton.elim _ ⟨⊥,inferInstance⟩)]
  exact not_congr Ideal.mem_bot

section
variable [Algebra.FiniteType ℂ A]

theorem closed_complexPoint (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    ∃ e : A →ₐ[ℂ] ℂ, complexPoint e = x := by
  have : LocallyOfFiniteType (toComplex A) := structure_finiteType A
  obtain ⟨e,he⟩ := spec_algHom (pointOfClosedPoint (toComplex A) x hx)
    (pointOfClosedPoint_comp _ _ _)
  exact ⟨e,by rw [complexPoint,he,pointOfClosedPoint_apply]⟩

theorem has_complexPoint (Z : Set (PrimeSpectrum A)) (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ e : A →ₐ[ℂ] ℂ, complexPoint e ∈ Z := by
  have : LocallyOfFiniteType (toComplex A) := structure_finiteType A
  have : JacobsonSpace (PrimeSpectrum A) := LocallyOfFiniteType.jacobsonSpace (toComplex A)
  obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints hne hZ
  obtain ⟨e,rfl⟩ := closed_complexPoint x hc
  exact ⟨e,hx⟩

theorem clopen_of_partition (U V : Set (PrimeSpectrum A)) (hu : IsClosed U) (hv : IsClosed V)
    (h : ∀ e : A →ₐ[ℂ] ℂ, complexPoint e ∈ V ↔ complexPoint e ∉ U) : IsClopen U := by
  have he : U = Vᶜ := by
    ext x
    change x ∈ U ↔ x ∉ V
    constructor
    · intro hx hx'
      obtain ⟨e,he,he'⟩ := has_complexPoint _ (hu.inter hv).isLocallyClosed ⟨x,hx,hx'⟩
      exact (h e).mp he' he
    · intro hx
      by_contra hx'
      obtain ⟨e,he⟩ := has_complexPoint _ (hu.union hv).isOpen_compl.isLocallyClosed
        ⟨x,fun h' => h'.elim hx' hx⟩
      exact he (Or.inr ((h e).mpr (fun hu' => he (Or.inl hu'))))
  exact ⟨hu,he.symm ▸ hv.isOpen_compl⟩

theorem idempotent_zero {a : A} (ha : IsIdempotentElem a)
    (h : ∀ e : A →ₐ[ℂ] ℂ, e a = 0) : a = 0 := by
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha IsIdempotentElem.zero
  rw [PrimeSpectrum.basicOpen_zero]
  ext x
  constructor
  · intro hx
    obtain ⟨e,he⟩ := has_complexPoint _ (PrimeSpectrum.basicOpen a).isOpen.isLocallyClosed ⟨x,hx⟩
    exact ((complexPoint_mem e a).mp he (h e)).elim
  · intro hx
    exact False.elim hx

end

def combine [Fintype G] (u : G → A) (h : CompleteOrthogonalIdempotents u) :
    (G → ℂ) →ₐ[ℂ] A where
  toFun a := ∑ i, a i • u i
  map_zero' := by simp
  map_one' := by simpa using h.complete
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_mul' a b := by
    classical
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,(h.idem i).eq,smul_smul]
      rfl
    · intro j _ hji
      rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,h.ortho hji.symm,smul_zero,smul_zero]
  commutes' c := by
    change ∑ i, c • u i = algebraMap ℂ A c
    rw [← Finset.smul_sum,h.complete,Algebra.smul_def,mul_one]

theorem assignment [Finite G] [Algebra.FiniteType ℂ A]
    (g : (A →ₐ[ℂ] ℂ) → G) (s : G → Set (PrimeSpectrum A))
    (hc : ∀ i, IsClosed (s i)) (hs : ∀ e i, complexPoint e ∈ s i ↔ g e = i) :
    ∃ x : (G → ℂ) →ₐ[ℂ] A, ∀ e : A →ₐ[ℂ] ℂ, e.comp x = Pi.evalAlgHom ℂ (fun _ => ℂ) (g e) := by
  classical
  let := Fintype.ofFinite G
  have hcl (i : G) : IsClopen (s i) := by
    let V := ⋃ j : {j // j ≠ i}, s j.val
    apply clopen_of_partition (s i) V (hc i) (isClosed_iUnion_of_finite fun j => hc j.val)
    intro e
    rw [hs]
    constructor
    · intro h he
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact j.property (((hs e j).mp hj).symm.trans he)
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨_,h⟩,(hs e _).mpr rfl⟩
  choose u hu hv using fun i => PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hcl i)
  have he (e : A →ₐ[ℂ] ℂ) (i : G) : e (u i) = if g e = i then 1 else 0 := by
    have hn : e (u i) ≠ 0 ↔ g e = i := by
      rw [← complexPoint_mem,← hs,hv]
      rfl
    split
    · rename_i h
      exact mul_left_cancel₀ (hn.mpr h) (((hu i).map e).eq.trans (mul_one _).symm)
    · rename_i h
      exact not_ne_iff.mp (mt hn.mp h)
  have ho : OrthogonalIdempotents u := by
    refine ⟨hu,fun i j hij => idempotent_zero ((hu i).mul (hu j)) (fun e => ?_)⟩
    rw [map_mul,he,he]
    by_cases h : g e = i
    · rw [h,ite_eq_right hij,mul_zero]
    · rw [ite_eq_right h,zero_mul]
  have ht : CompleteOrthogonalIdempotents u := by
    refine ⟨ho,(sub_eq_zero.mp (idempotent_zero (ho.isIdempotentElem_sum.one_sub) ?_)).symm⟩
    intro e
    simp [map_sum,he]
  refine ⟨combine u ht,fun e => AlgHom.ext fun a => ?_⟩
  change e (∑ i, a i • u i) = a (g e)
  rw [map_sum,Finset.sum_eq_single_of_mem (g e) (Finset.mem_univ _)]
  · rw [map_smul,he,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro j _ hj
    rw [map_smul,he,ite_eq_right hj.symm,smul_zero]

end NcCubic.Paper.SchemeAut.Constant
