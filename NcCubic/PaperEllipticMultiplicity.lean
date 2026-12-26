/- Passing the transverse order calculation from the cone to the
actual local rings on every projective chart. For the order on X,
add the equation ideal of X before comparing the two ideals. -/
module

public import NcCubic.PaperEllipticTransverse

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry
open CriticalCover (GrIdeal embedding)
open Degeneracy (chart sections grading normalize)
open ProjectiveSpectrum.Proj (homogeneousIdealSheaf chartFraction_mem_homogeneousIdealSheaf_iff
  exists_chartFraction_eq)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

variable (a : Coord)

theorem chart_image (I : GrIdeal Coord) :
    (embedding I).ker.ideal (chart a) = I.toIdeal.map (normalize a) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [ker_chart,Ideal.map_le_iff_le_comap]
  rw [show RingHom.ker (Degeneracy.test a J) = Ideal.comap (normalize a) J by
    ext p
    simp only [RingHom.mem_ker,Degeneracy.test,RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_comap]]

theorem homogeneous_lift (d : sections a) : ∃ (n : ℕ) (p : S), p.IsHomogeneous n ∧ normalize a p = d := by
  obtain ⟨n,b,hb⟩ := exists_chartFraction_eq (grading 2 0) (isHomogeneous_X ℂ a) Nat.one_pos d
  have hh : b.val ∈ grading 2 0 n := by simpa using b.property
  refine ⟨n,b,hh,?_⟩
  rw [Degeneracy.normalize,RingHom.comp_apply,
    DegreeOneChart.dehom_of_mem (grading 2 0) (s := X a) (isHomogeneous_X ℂ a)
      (n := n) (a := b.val) hh]
  exact hb

theorem clear_power (I : GrIdeal Coord) {p : S} {n : ℕ} (hp : p.IsHomogeneous n)
    (hm : normalize a p ∈ I.toIdeal.map (normalize a)) :
    ∃ l : ℕ, X a ^ l * p ∈ I.toIdeal := by
  have hh : p ∈ grading 2 0 (n • 1) := by simpa using hp
  rw [← chart_image,Degeneracy.normalize,RingHom.comp_apply,
    DegreeOneChart.dehom_of_mem (grading 2 0) (s := X a) (isHomogeneous_X ℂ a)
      (n := n) (a := p) hp] at hm
  exact (chartFraction_mem_homogeneousIdealSheaf_iff _ I (isHomogeneous_X ℂ a)
    Nat.one_pos n ⟨_,hh⟩).mp hm

def fourth (I : GrIdeal Coord) : GrIdeal Coord where
  toSubmodule := I.toIdeal ^ 4
  is_homogeneous' := by
    rw [show 4 = 2 + 2 by decide,pow_add,pow_two]
    have h := I.isHomogeneous.mul I.isHomogeneous
    exact h.mul h

variable {g : Forms} (hg : ResidualZero.FixedSmooth g) {s t : Fin 2}
abbrev H := DegeneracySupport.hypersurface (planes hg)

theorem cubic_ker : (embedding (cubic hg)).ker = H hg := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro J
  rw [ker_chart,H,DegeneracySupport.hypersurface,Degeneracy.cubicIdeal,
    Degeneracy.cut_test,Set.range_const]
  rfl

theorem fourth_chart :
    (H hg).ideal (chart a) ⊔ (E hg s).ideal (chart a)^4 =
      (cubic hg ⊔ fourth (axis hg s)).toIdeal.map (normalize a) := by
  rw [← cubic_ker,← axis_ker,chart_image,chart_image,HomogeneousIdeal.toIdeal_sup,
    Ideal.map_sup,← Ideal.map_pow]
  rfl

theorem third_chart (hst : s ≠ t) :
    (D hg).ideal (chart a) ≤ (H hg).ideal (chart a) ⊔ (E hg s).ideal (chart a)^3 := by
  rw [← divisor_ker,← cubic_ker,← axis_ker,chart_image,chart_image,chart_image,← Ideal.map_pow,
    ← Ideal.map_sup]
  exact Ideal.map_mono (upper_bound hg hst)

theorem not_fourth (hst : s ≠ t) (q : Ideal (sections a)) [q.IsPrime]
    (hq : (E hg s).ideal (chart a) ≤ q) (d : sections a) (hd : d ∉ q) :
    d * normalize a (term g t) ∉ (H hg).ideal (chart a) ⊔ (E hg s).ideal (chart a)^4 := by
  intro h
  let P := q.comap (normalize a)
  rw [← axis_ker,chart_image,Ideal.map_le_iff_le_comap] at hq
  obtain ⟨n,p,hp,rfl⟩ := homogeneous_lift a d
  rw [← map_mul,fourth_chart] at h
  obtain ⟨l,hl⟩ := clear_power a _ (hp.mul (term_degree hg t)) h
  rw [← mul_assoc] at hl
  have hm := exact_order hg P hst hq _ hl
  have hx : X a ∉ P := by
    rw [show P = q.comap _ from rfl,Ideal.mem_comap,Degeneracy.normalize,RingHom.comp_apply,
      DegreeOneChart.dehom_self (grading 2 0) (s := X a) (isHomogeneous_X ℂ a),map_one]
    exact (Ideal.IsPrime.ne_top inferInstance) ∘ (Ideal.eq_top_iff_one q).mpr
  exact hx (Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) l
    ((Ideal.IsPrime.mem_or_mem (inferInstance : P.IsPrime) hm).resolve_right hd))

def Multiplicity (s : Fin 2) : Prop :=
  ∀ (a : Coord) (q : Ideal (sections a)) [q.IsPrime], (E hg s).ideal (chart a) ≤ q →
    let φ := algebraMap (sections a) (Localization.AtPrime q)
    let J := ((D hg).ideal (chart a)).map φ
    let I := ((H hg).ideal (chart a)).map φ
    let L := ((E hg s).ideal (chart a)).map φ
    J ≤ I ⊔ L ^ 3 ∧ ¬ J ≤ I ⊔ L ^ 4

theorem multiplicity (s : Fin 2) : Multiplicity hg s := by
  obtain ⟨t,hst⟩ := exists_ne s
  intro a q _ hq
  let φ := algebraMap (sections a) (Localization.AtPrime q)
  dsimp only
  rw [← Ideal.map_pow,← Ideal.map_pow,← Ideal.map_sup,← Ideal.map_sup]
  refine ⟨Ideal.map_mono (third_chart a hg hst.symm),fun h => ?_⟩
  have ht : normalize a (term g t) ∈ (D hg).ideal (chart a) := by
    rw [D,Degeneracy.cut_chart]
    exact Ideal.subset_span ⟨t,rfl⟩
  obtain ⟨d,hd,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
    (Localization.AtPrime q) _ _).mp (h (Ideal.mem_map_of_mem φ ht))
  exact not_fourth a hg hst.symm q hq d hd he

end NcCubic.Paper.Split
