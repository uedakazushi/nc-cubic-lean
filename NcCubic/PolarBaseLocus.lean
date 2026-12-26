/- Relating base loci on complex projective space to base loci on
the punctured local spectrum at the cone vertex. -/
module
public import NcCubic.PolarCharts

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction IsLocalRing
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (F : Equation N ℂ)
abbrev m := maximalIdeal (Local F)

theorem localize_compl {P : Ideal (Local F)} (hn : ¬m F ≤ P) :
    ¬vertex F ≤ P.comap (loc F) := by
  intro h
  apply hn
  rw [m,← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_le_iff_le_comap.mpr h

theorem everywhere_free {p : Tuple N} (hp : Everywhere F p) :
    FreeAway (vertex F) (reduce F p) := by
  apply (radical_iff F _).mpr
  intro x hx hf
  obtain ⟨i,hi⟩ := exists_ne _ (hp x hx hf)
  exact ⟨_,entry _ i,hi⟩

theorem free_germ {p : Tuple N} (hp : Everywhere F p) :
    FreeAway (m F) (germ F p) := by
  rw [free_iff]
  intro P hP hn
  exact (free_iff _).mp (everywhere_free F hp) _ (hP.comap (loc F)) (localize_compl F hn)

theorem prime_le_vertex {x : Vec N} (hx : x ≠ 0) (hf : eval x F.form = 0) :
    (point F x hx hf).asHomogeneousIdeal.toIdeal ≤ vertex F := by
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hm : p ∈ (ambientPoint x hx).asHomogeneousIdeal.toIdeal := by
    rw [← embedding_point F x hx hf]
    exact ha
  have h0 := homogeneousComponent_mem_of_mem (ambientPoint x hx).asHomogeneousIdeal.isHomogeneous hm 0
  rw [homogeneousComponent_zero] at h0
  have he : eval x (C (p.coeff 0)) = 0 :=
    Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) h0
  rw [eval_C] at he
  apply (vertex_mem F p).mpr
  simpa [← aeval_eq_eval,aeval_zero,constantCoeff] using he

theorem everywhere_of_germ {p : Tuple N} {d : ℕ} (hh : ∀ i, (p i).IsHomogeneous d)
    (hg : FreeAway (m F) (germ F p)) : Everywhere F p := by
  intro x hx hf hz
  let P := (point F x hx hf).asHomogeneousIdeal.toIdeal
  have hP : P.IsPrime := (point F x hx hf).isPrime
  have hle : P ≤ vertex F := prime_le_vertex F hx hf
  have hpl : (P.map (loc F)).IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime _ hle
  have he : (P.map (loc F)).comap (loc F) = P :=
    Ideal.under_map_of_isLocalizationAtPrime _ hle
  have hn : ¬m F ≤ P.map (loc F) := by
    intro hc
    obtain ⟨i,hi⟩ := exists_ne _ hx
    have hv : Q F (X i) ∈ vertex F := (vertex_mem _ _).mpr (by simp)
    have hm := hc ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Local F) (vertex F) _).mpr hv)
    have hxP : Q F (X i) ∈ P := by rw [← he]; exact hm
    have h0 := (mem_point F x hx hf (isHomogeneous_X _ i)).mp hxP
    exact hi (by simpa using h0)
  obtain ⟨i,hi⟩ := (free_iff _).mp hg _ hpl hn
  exact hi (Ideal.mem_map_of_mem (loc F)
    ((mem_point F x hx hf (hh i)).mpr (congrFun hz i)))

end NcCubic.Paper.Polar
