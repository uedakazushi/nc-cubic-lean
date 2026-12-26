/- Standard charts detect equality of the actual quasi-coherent ideal sheaves. -/
module
public import NcCubic.DegeneracyCharts
public import NcCubic.PaperThickeningChart
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open MvPolynomial BlockRank AlgebraicGeometry Paper.DegreeOneChart
open ProjectiveSpectrum.Proj (homogeneousIdealSheaf
  homogeneousIdealSheaf_ideal_basicOpen_eq_span_range)
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k m : ℕ}
abbrev grading (k m : ℕ) := homogeneousSubmodule (BlockIndex k m) ℂ
abbrev space (k m : ℕ) : Scheme := Proj (grading k m)
abbrev chart (a : BlockIndex k m) : (space k m).affineOpens :=
  ⟨Proj.basicOpen (grading k m) (X a),
    Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X ℂ a) Nat.one_pos⟩

theorem cover : (⨆ a : BlockIndex k m, (chart a).1) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top (grading k m) (fun i => X i)
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  exact fun _ hd _ hf =>
    Stacks.AlgebraicGeometry.ProjPolyChart.mem_span_X_of_mem_homogeneousSubmodule hd hf

variable (a : BlockIndex k m)
abbrev sections (a : BlockIndex k m) := Γ(space k m, (chart a).1)

def normalize : Poly k m →+* sections a :=
  (Proj.awayToSection (grading k m) (X a)).hom.comp (dehom (grading k m) (isHomogeneous_X ℂ a))

def test (J : Ideal (sections a)) : Poly k m →+* (sections a ⧸ J) :=
  (Ideal.Quotient.mk J).comp (normalize a)

theorem test_coord (J : Ideal (sections a)) : coords (test a J) a = 1 := by
  rw [coords, test, normalize, RingHom.comp_apply, RingHom.comp_apply,
    dehom_self (grading k m) (s := X a) (isHomogeneous_X ℂ a), map_one, map_one]

variable {ι : Type} [Finite ι] (v : ι → Poly k m) {d : ℕ} (hv : ∀ i, (v i).IsHomogeneous d)

def homogeneousSpan : HomogeneousIdeal (grading k m) where
  toSubmodule := Ideal.span (Set.range v)
  is_homogeneous' := Ideal.homogeneous_span _ _ <| by
    rintro _ ⟨i,rfl⟩
    exact ⟨d,(mem_homogeneousSubmodule d _).mpr (hv i)⟩

def cut : (space k m).IdealSheafData :=
  homogeneousIdealSheaf (grading k m) (homogeneousSpan v hv)

theorem cut_chart :
    (cut v hv).ideal (chart a) = Ideal.span (Set.range fun i => normalize a (v i)) := by
  have h (i : ι) : v i ∈ grading k m (d • 1) := by
    rw [show d • (1 : ℕ) = d by simp]
    exact hv i
  refine (homogeneousIdealSheaf_ideal_basicOpen_eq_span_range (grading k m)
    (homogeneousSpan v hv) (isHomogeneous_X ℂ a) Nat.one_pos v (fun _ => d) h rfl).trans ?_
  congr 2
  funext i
  rw [normalize, RingHom.comp_apply, dehom_of_mem (grading k m) (s := X a)
    (isHomogeneous_X ℂ a) (n := d) (a := v i) (hv i)]
  rfl

theorem cut_test (J : Ideal (sections a)) :
    (cut v hv).ideal (chart a) ≤ J ↔ Ideal.span (Set.range v) ≤ RingHom.ker (test a J) := by
  rw [cut_chart, Ideal.span_le, Set.range_subset_iff, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, test, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]


/-- The ideal representing a vanishing condition on *all* quotient rings
of every standard chart, including quotients with nilpotents. -/
def Represents (D : (space k m).IdealSheafData)
    (P : ∀ a : BlockIndex k m, Ideal (sections a) → Prop) : Prop :=
  ∀ a J, D.ideal (chart a) ≤ J ↔ P a J

theorem represents_unique {D D' : (space k m).IdealSheafData}
    {P : ∀ a : BlockIndex k m, Ideal (sections a) → Prop}
    (h : Represents D P) (h' : Represents D' P) : D = D' := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart cover
  intro i
  exact le_antisymm ((h i _).mpr ((h' i _).mp le_rfl)) ((h' i _).mpr ((h i _).mp le_rfl))

variable {F : Poly k m} (hF : F.IsHomogeneous 3) (j : ℕ)

def ambientIdeal (hF : F.IsHomogeneous 3) (j : ℕ) : (space k m).IdealSheafData :=
  cut (equation F j) (equation_degree hF j)

def cubicIdeal (hF : F.IsHomogeneous 3) : (space k m).IdealSheafData :=
  cut (fun _ : Unit => F) (fun _ => hF)

def ambientZero (F : Poly k m) (j : ℕ) (a : BlockIndex k m) (J : Ideal (sections a)) : Prop :=
  (ambientTensor (test a J) a (test_coord a J) F)^j = 0

def restrictedZero (F : Poly k m) (j : ℕ) (a : BlockIndex k m) (J : Ideal (sections a)) : Prop :=
  FiberZero (test a J) a (test_coord a J) F j

theorem ambient_sheaf :
    Represents (ambientIdeal hF j) (ambientZero F j) := by
  intro i J
  rw [ambientIdeal, cut_test, ambientZero, ambient_criterion]
  rfl

theorem restricted_sheaf (hs : Isolated F) :
    Represents (cubicIdeal hF ⊔ ambientIdeal hF j) (restrictedZero F j) := by
  intro i J
  change (cubicIdeal hF).ideal (chart i) ⊔ (ambientIdeal hF j).ideal (chart i) ≤ J ↔ _
  rw [sup_le_iff, cubicIdeal, cut_test, ambientIdeal, cut_test, restrictedZero,
    fiber_criterion _ hF _ _ hs]
  simp only [Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, forall_const, equations]

theorem ideal_characterization (hs : Isolated F) (D : (space k m).IdealSheafData) :
    (Represents D (ambientZero F j) ↔ D = ambientIdeal hF j) ∧
    (Represents D (restrictedZero F j) ↔ D = cubicIdeal hF ⊔ ambientIdeal hF j) :=
  ⟨⟨fun h => represents_unique h (ambient_sheaf hF j), fun e => e.symm ▸ ambient_sheaf hF j⟩,
   ⟨fun h => represents_unique h (restricted_sheaf hF j hs),
    fun e => e.symm ▸ restricted_sheaf hF j hs⟩⟩

end NcCubic.Degeneracy
