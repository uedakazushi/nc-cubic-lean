/- Scheme-theoretic coordinate curves. A polynomial vanishing modulo
their defining equations vanishes after restriction to the corresponding
coordinate plane and reduction by the smooth plane cubic. -/
module

public import NcCubic.PaperEllipticDivisor

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory ResidualZero
open Degeneracy hiding equation partials
open CriticalCover (embedding locus)
open Join (slot)
open ProjectiveSpectrum.Proj (homogeneousIdealSheaf homogeneousIdealSheaf_ideal_basicOpen
  chartFraction_mem_homogeneousIdealSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem ker_chart {k m : ℕ} (I : CriticalCover.GrIdeal (BlockIndex k m))
    (a : BlockIndex k m) (J : Ideal (sections a)) :
    (embedding I).ker.ideal (chart a) ≤ J ↔ I.toIdeal ≤ RingHom.ker (test a J) := by
  constructor
  · intro h p hp
    rw [← sum_homogeneousComponent p]
    apply Ideal.sum_mem
    intro n _
    have hb := homogeneousComponent_mem_of_mem I.isHomogeneous hp n
    have hh := homogeneousComponent_isHomogeneous n p
    have hv : homogeneousComponent n p ∈ grading k m (n • 1) := by
      rw [show n • (1 : ℕ) = n by simp]
      exact hh
    rw [RingHom.mem_ker,test,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
      Degeneracy.normalize,RingHom.comp_apply,
      DegreeOneChart.dehom_of_mem (grading k m) (s := X a) (isHomogeneous_X ℂ a)
        (n := n) (a := homogeneousComponent n p) hh]
    exact h (chartFraction_mem_homogeneousIdealSheaf _ I
      (isHomogeneous_X ℂ a) Nat.one_pos n ⟨_,hv⟩ hb)
  · intro h
    change (homogeneousIdealSheaf (grading k m) I).ideal (chart a) ≤ _
    unfold Degeneracy.chart
    rw [homogeneousIdealSheaf_ideal_basicOpen _ _ (isHomogeneous_X ℂ a) Nat.one_pos,
      Ideal.span_le]
    rintro _ ⟨n,b,hb,rfl⟩
    have hh : b.val ∈ grading k m n := by simpa using b.property
    have he := h hb
    rw [RingHom.mem_ker,test,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
      Degeneracy.normalize,RingHom.comp_apply,
      DegreeOneChart.dehom_of_mem (grading k m) (s := X a) (isHomogeneous_X ℂ a)
        (n := n) (a := b.val) hh] at he
    exact he

variable {g : Forms} (hg : FixedSmooth g) (s : Fin 2)
abbrev axis := Join.joinIdeal {s} 0 (curves hg)

theorem axis_le (P : Ideal S) [P.IsPrime] (ht : term g s ∈ P)
    (hx : ∀ t, t ≠ s → ∀ i, X (slot t i) ∈ P) : (axis hg s).toIdeal ≤ P := by
  change Join.cone (p := Join.equation {s} 0 g) Finset.univ ≤ _
  rw [Join.cone_eq]
  refine (Ideal.radical_mono ?_).trans (Ideal.IsPrime.radical inferInstance).le
  rw [Ideal.span_le]
  rintro _ ⟨(t | ⟨t,i⟩ | j),_,rfl⟩
  · rw [Join.equation,Finset.mem_singleton.mp t.property]
    exact ht
  · exact hx t (by simpa using Finset.mem_compl.mp t.property) i
  · exact Fin.elim0 j

theorem axis_bound :
    (axis hg s).toIdeal ≤ (Ideal.span {g s}).comap (planeMap s).toRingHom := by
  have : (Ideal.span {g s}).IsPrime :=
    (Ideal.span_singleton_prime (ternary_prime hg s).ne_zero).mpr (ternary_prime hg s)
  apply axis_le
  · change planeMap s (term g s) ∈ Ideal.span {g s}
    rw [planeMap_term]
    exact Ideal.mem_span_singleton_self _
  · intro t ht i
    change planeMap s (X (slot t i)) ∈ Ideal.span {g s}
    simp [planeMap,slot,ht]

theorem axis_iff {R : Type} [CommRing R] (φ : S →+* R) :
    (axis hg s).toIdeal ≤ RingHom.ker φ ↔ φ (term g s) = 0 ∧
      ∀ t, t ≠ s → ∀ i, φ (X (slot t i)) = 0 := by
  constructor
  · intro h
    have hm (i) : Join.equation {s} 0 g i ∈ (axis hg s).toIdeal := by
      change _ ∈ Join.cone (p := Join.equation {s} 0 g) Finset.univ
      rw [Join.cone_eq]
      exact Ideal.le_radical (Ideal.subset_span ⟨i,Finset.mem_univ _,rfl⟩)
    exact ⟨h (hm (.inl ⟨s,by simp⟩)),fun t ht i =>
      h (hm (.inr (.inl (⟨t,by simpa⟩,i))))⟩
  · rintro ⟨h,hx⟩ x hx'
    have he : (φ.comp (rename (slot s)).toRingHom).comp (planeMap s).toRingHom = φ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [planeMap]
      · rintro (⟨t,i⟩|j)
        · by_cases ht : t = s
          · subst t
            simp [planeMap,slot]
          · simpa [planeMap,ht,slot] using (hx t ht i).symm
        · exact Fin.elim0 j
    obtain ⟨p,hp⟩ := Ideal.mem_span_singleton.mp (show planeMap s x ∈ Ideal.span {g s} from axis_bound hg s hx')
    rw [RingHom.mem_ker,← he]
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hp,map_mul,
      show φ (rename (slot s) (g s)) = 0 from h,zero_mul]

theorem axis_ker : (embedding (axis hg s)).ker = E hg s := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro J
  rw [ker_chart,axis_iff,E,DegeneracySupport.chart_elliptic,
    DegeneracySupport.radial_iff (planes hg) _ (center_zero (test a J)),plane_eq]
  exact ⟨fun h => ⟨center_zero _,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩

theorem curve_integral : IsIntegral (E hg s).subscheme := by
  obtain ⟨e,_⟩ := closed_iso _ _ (axis_ker hg s)
  have : IsIntegral (locus (axis hg s)) :=
    (Join.projective_join {s} 0 (curves hg) (j := 0) (by simp)).1
  exact IsIntegral.of_isIso e.hom

end NcCubic.Paper.Split
