/- Joins and critical schemes as closed subschemes of the same projective
space. The support calculation is made at all homogeneous primes. -/
module

public import NcCubic.PaperSupportAlgebra

@[expose] public noncomputable section
namespace NcCubic.Paper.DegeneracySupport
open MvPolynomial AlgebraicGeometry CategoryTheory
open Degeneracy
open BlockRank (Potentials Poly)
open PlaneGradient (total total_homogeneous)
open CriticalCover (SmoothPlanes Chosen Remaining partition partialGrad partial_quadrics allGrad
  total_quadrics partialIdeal deltaIdeal)
open ProjectiveSpectrum.Proj (mem_supportSet_homogeneousIdealSheaf_iff homogeneousIdealSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

abbrev hypersurface := cubicIdeal (total_homogeneous f h.1)
abbrev degeneration (r : ℕ) := ambientIdeal (total_homogeneous f h.1) (r+1)

def gamma (L : Finset (Fin k)) : (space k m).IdealSheafData :=
  cut (partialGrad f L) (partial_quadrics h L).1

def delta : (space k m).IdealSheafData :=
  cut (allGrad f) (total_quadrics h).1

def residual : (space k m).IdealSheafData := hypersurface h ⊔ delta h

def outside (L : Finset (Fin k)) (i : Remaining L m) : Poly k m :=
  X (partition L m (.inr i))

theorem outside_degree (L : Finset (Fin k)) (i : Remaining L m) :
    (outside L i).IsHomogeneous 1 := isHomogeneous_X _ _

/-- The join J_L is cut out by the coordinates outside L (all central ones
included) and the ternary restrictions in L. -/
def join (L : Finset (Fin k)) : (space k m).IdealSheafData :=
  cut (outside L) (outside_degree L (m := m)) ⊔
    cut (fun s : L => planeForm f s) (fun s => plane_degree h s)

abbrev elliptic (s : Fin k) : (space k m).IdealSheafData := join h {s}

theorem gamma_eq (L : Finset (Fin k)) :
    gamma h L = homogeneousIdealSheaf (grading k m) (partialIdeal h L) := rfl

theorem delta_eq : delta h = homogeneousIdealSheaf (grading k m) (deltaIdeal h) := rfl

variable {ι : Type} [Finite ι] {d : ℕ} (v : ι → Poly k m) (hv : ∀ i, (v i).IsHomogeneous d)
    (x : space k m) (a : BlockIndex k m) (J : Ideal (sections a))

abbrev residue := Ideal.Quotient.mk x.asHomogeneousIdeal.toIdeal

omit [Finite ι] in
theorem mem_cut :
    x ∈ (cut v hv).support ↔ ∀ i, residue x (v i) = 0 := by
  have he := mem_supportSet_homogeneousIdealSheaf_iff (grading k m) (homogeneousSpan v hv) x
  refine he.trans ?_
  change Ideal.span (Set.range v) ≤ x.asHomogeneousIdeal.toIdeal ↔ _
  simp only [Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, residue,
    Ideal.Quotient.eq_zero_iff_mem]

theorem chart_cut :
    (cut v hv).ideal (chart a) ≤ J ↔ ∀ i, test a J (v i) = 0 := by
  rw [cut_test, Ideal.span_le, Set.range_subset_iff]
  rfl

include h in
theorem join_iff {R : Type} [CommRing R] (φ : Poly k m →+* R) (L : Finset (Fin k)) :
    ((∀ i, φ (outside L i) = 0) ∧ (∀ s : L, φ (planeForm f s) = 0)) ↔
      OnJoin (values φ (total f)) (coords φ) L := by
  constructor
  · rintro ⟨ho,hp⟩
    have hu : CenterZero (coords φ) := fun j => ho (.inr j)
    exact ⟨hu, fun t ht i => ho (.inl (⟨t,ht⟩,i)),
      fun t ht => (radial_iff h φ hu t).mpr (hp ⟨t,ht⟩)⟩
  · rintro ⟨hu,hx,hp⟩
    refine ⟨?_,fun s => (radial_iff h φ hu s).mp (hp _ s.2)⟩
    rintro (⟨⟨t,ht⟩,i⟩ | j)
    · exact hx t ht i
    · exact hu j

theorem chart_join (L : Finset (Fin k)) :
    (join h L).ideal (chart a) ≤ J ↔
      OnJoin (values (test a J) (total f)) (coords (test a J)) L := by
  rw [join, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, sup_le_iff,
    chart_cut, chart_cut, join_iff h]

theorem mem_join (L : Finset (Fin k)) :
    x ∈ (join h L).support ↔ OnJoin (values (residue x) (total f)) (coords (residue x)) L := by
  rw [join, Scheme.IdealSheafData.support_sup]
  change x ∈ (cut _ _).support ∧ x ∈ (cut _ _).support ↔ _
  rw [mem_cut, mem_cut, join_iff h]

theorem mem_gamma (I : Finset (Fin k)) :
    x ∈ (gamma h I).support ↔ ∀ t ∈ I, Critical (values (residue x) (total f)) t := by
  rw [gamma, mem_cut]
  exact ⟨fun h' t ht i => h' (⟨t,ht⟩,i),fun h' i => h' _ i.1.2 i.2⟩

theorem mem_delta :
    x ∈ (delta h).support ↔ ∀ t, Critical (values (residue x) (total f)) t := by
  rw [delta, mem_cut]
  exact ⟨fun h' t i => h' (t,i),fun h' i => h' i.1 i.2⟩

theorem mem_deg (r : ℕ) :
    x ∈ (degeneration h r).support ↔
      conditions (values (residue x) (total f)) Finset.univ (r+1) (coords (residue x)) := by
  rw [degeneration, ambientIdeal, mem_cut, ← equations_le, equations, Ideal.span_le,
    Set.range_subset_iff]
  rfl

def rankSupport (r : ℕ) : Set (space k m) :=
  (⋃ I : Finset (Fin k), ⋃ (_ : I.card = k-r), ((gamma h I).support : Set _)) ∪
  (⋃ L : Finset (Fin k), ⋃ (_ : L.card = r+1), ((join h L).support : Set _))

theorem support_eq (r : ℕ) :
    ((degeneration h r).support : Set (space k m)) = rankSupport h r := by
  ext x
  let _ := x.isPrime
  simp only [SetLike.mem_coe, mem_deg, rankSupport, Set.mem_union, Set.mem_iUnion,
    mem_gamma, mem_join, exists_prop]
  exact support_iff _ _ (critical_of_off h (residue x))

theorem restricted_support_eq (r : ℕ) :
    ((hypersurface h ⊔ degeneration h r).support : Set (space k m)) =
      ((hypersurface h).support : Set (space k m)) ∩ rankSupport h r := by
  rw [Scheme.IdealSheafData.support_sup, ← support_eq]
  rfl

end NcCubic.Paper.DegeneracySupport
