/- A-v66, Theorem pg-relative-stack-algebraic. The stacks are
formed using the action of PGL on the projective parameter schemes.
For both fibre descriptions we use the same forgetful morphism as
for affineness and finite type. -/
module
public import NcCubic.PaperRelativeForget
public import NcCubic.PaperRelativeFibres
public import NcCubic.PaperRelativeGeometric
public import NcCubic.PaperStackModels
public import NcCubic.PaperRelativePGLChangeGeometry
public import NcCubic.PaperRelativeLinear

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory StackQuotient Family RelativePGL RelativeFibre
open Stacks.Groupoids SchemeOrbit
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def RelativeStatement : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    let hN := Nat.succ_pos (n+1)
    RelativePGL.GeometricAction hN ∧ Moving.LocalLinearization (n+1) ∧ Stabilizers hN ∧
    (∃ C : BigFppfSite.{0}, Sites C hN ∧ Supports C hN) ∧
    ∀ (C : BigFppfSite.{0}) (s : Supports C hN),
      s.pair.FiniteTypeDM ∧ s.cubic.FiniteTypeDM ∧ s.Isotropy ∧ s.Forgetful ∧
      ∀ t : Sites C hN, s.Comparison t.pair t.cubic ∧ s.ComplexPoints t ∧
        ∀ F : Equation (n+2) ℂ, (t.residual F).FiniteTypeDM ∧
          (t.fixed F).FiniteTypeDM ∧ s.FibreComparison t F

theorem relative_of_presentations
    (hf : FixedStatement)
    (ha : ∀ {C : BigFppfSite.{0}} {G : GroupoidScheme Base} (H : Suitable C G),
      Smooth G.source.left → H.HasModel)
    (hu : ∀ {C : BigFppfSite.{0}} {G : GroupoidScheme Base} (H : Suitable C G),
      Smooth G.source.left → Unramified (absolutePair G) → Nonempty (Slice.Cover H))
    (hp : ∀ (n : ℕ), 3 ≤ n →
      ∀ {C : BigFppfSite.{0}} (s : Supports C (Nat.succ_pos (n+1))),
        AutStack.AffineOfFiniteType C Base s.cubic.base s.forgetMorphism) :
    RelativeStatement := by
  intro n hn hN
  obtain ⟨B,t,b,-⟩ := exists_common hN ∅
  refine ⟨geometric_action hN (by omega),Moving.localLinearization (by omega),
    stabilizers hN,⟨B,t,b⟩,?_⟩
  intro C s
  have hP := source_smooth hN (projectivePairAction hN)
  have hC := source_smooth hN (projectiveAction hN)
  obtain ⟨uP⟩ := hu s.pair hP (pair_absolute hN)
  obtain ⟨uC⟩ := hu s.cubic hC (cubic_absolute hN)
  refine ⟨s.pair_of_model (ha s.pair hP) uP,s.cubic_of_model (ha s.cubic hC) uC,
    s.isotropy,s.forgetful_of_tests (hp n hn s),?_⟩
  intro t
  refine ⟨s.comparison t.pair t.cubic,s.complexPoints t,?_⟩
  intro F
  have := (gerbe_source_etale F).1
  exact ⟨Supports.residual_dm t F (ha (t.residual F) inferInstance),
    ((hf n hn F).2.2 C (t.fixed F)).1,s.fibreComparison t F⟩

end NcCubic.Paper
