/- Project and restrict the Jacobian tensor on a normalized affine chart. -/
module
public import NcCubic.DegeneracyPolynomials

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open MvPolynomial BlockRank Module ExteriorAlgebra
open scoped Classical

variable {k m : ℕ} {R : Type*} [CommRing R] (φ : Poly k m →+* R)

def differential (G : Poly k m) : Dual R (Point k m R) where
  toFun v := ∑ a, v a * φ (pderiv a G)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem differential_apply (G : Poly k m) (v : Point k m R) :
    differential φ G v = ∑ a, v a * φ (pderiv a G) := rfl

theorem differential_active (G : Poly k m) (s : Fin k) (i : Fin 3) :
    differential φ G (direction s i) = values φ G s i := by
  change Pi.single (.inl (s,i)) (1 : R) ⬝ᵥ (fun a => φ (pderiv a G)) = _
  exact single_one_dotProduct _ _

variable {F : Poly k m} (hF : F.IsHomogeneous 3)

include hF in
theorem differential_euler :
    differential φ F (coords φ) = 3 • φ F := by
  simpa only [differential_apply, coords, map_sum, map_mul, map_nsmul] using
    congrArg φ hF.sum_X_mul_pderiv

def Isolated (F : Poly k m) : Prop :=
  ∀ x : Point k m ℂ, (∀ a, eval x (pderiv a F) = 0) → x = 0

/- The gradient has a section on every standard chart, including
arbitrary infinitesimal test schemes in that chart. -/
include hF in
theorem exists_normal (hs : Isolated F) (a : BlockIndex k m) (ha : coords φ a = 1) :
    ∃ w, differential φ F w = 1 := by
  have hx : X a ∈ (Ideal.span (Set.range fun i => pderiv i F)).radical := by
    rw [GradientSyzygy.cubic_gradient_radical F hF hs, mem_vanishingIdeal_iff]
    simp
  obtain ⟨n, hn⟩ := hx
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
  refine ⟨fun i => φ (c i), ?_⟩
  change φ (X a) = 1 at ha
  simpa only [differential_apply, map_sum, map_mul, map_pow, ha, one_pow] using congrArg φ hc

def raw (G : Poly k m) : Ext R (Point k m R) := sumBiv m (values φ G) Finset.univ

theorem raw_tangent (G : Poly k m) : contract (differential φ G) (raw φ G) = 0 :=
  tangent_sum _ _ (differential_active φ G) _

abbrev chartCovector (a : BlockIndex k m) : Dual R (Point k m R) := LinearMap.proj a

variable (a : BlockIndex k m) (ha : coords φ a = 1)

/-- Differential of the ratio chart x ↦ x/xₐ at xₐ = 1. -/
def chartProjection (ha : coords φ a = 1) :
    Point k m R →ₗ[R] LinearMap.ker (chartCovector (R := R) a) :=
  (project (coords φ) (chartCovector a)).codRestrict _ fun v => by
    change (project (coords φ) (chartCovector a) v) a = 0
    simp [project_apply, chartCovector, ha]

def ambientTensor (ha : coords φ a = 1) (G : Poly k m) :
    Ext R (LinearMap.ker (chartCovector (R := R) a)) :=
  map (chartProjection φ a ha) (raw φ G)

theorem chart_inclusion (G : Poly k m) :
    map (LinearMap.ker (chartCovector (R := R) a)).subtype (ambientTensor φ a ha G) =
      map (project (coords φ) (chartCovector a)) (raw φ G) := by
  rw [ambientTensor, ← AlgHom.comp_apply, map_comp_map]
  rfl

include ha in
theorem chart_injective :
    Function.Injective (map (LinearMap.ker (chartCovector (R := R) a)).subtype) := by
  apply map_injective_of_leftInverse _ (chartProjection φ a ha)
  intro v
  apply Subtype.ext
  change project (coords φ) (chartCovector a) v.val = v.val
  rw [project_apply, show chartCovector a v.val = 0 from v.property, zero_smul, sub_zero]

theorem ambient_criterion (G : Poly k m) (j : ℕ) :
    (ambientTensor φ a ha G)^j = 0 ↔ equations G j ≤ RingHom.ker φ := by
  let : Algebra ℂ R := (φ.comp C).toAlgebra
  rw [← (chart_injective φ a ha).eq_iff, map_pow, chart_inclusion, map_zero, equations_le]
  exact ambient_vanishing _ _ _ ha j

abbrev fiberTangent (G : Poly k m) := tangent (chartCovector a) (differential φ G)

def inclusion (G : Poly k m) :
    fiberTangent φ a G →ₗ[R] LinearMap.ker (chartCovector (R := R) a) :=
  Submodule.inclusion inf_le_left

/-- The restricted bivector is specified intrinsically by its pushforward. -/
def Restriction (ha : coords φ a = 1) (G : Poly k m) (q : Ext R (fiberTangent φ a G)) : Prop :=
  map (inclusion φ a G) q = ambientTensor φ a ha G

include hF ha in
theorem restriction_unique (hs : Isolated F) (hx : φ F = 0) :
    ∃! q, Restriction φ a ha F q := by
  obtain ⟨w,hw⟩ := exists_normal φ hF hs a ha
  have hd := differential_euler φ hF
  rw [hx, smul_zero] at hd
  let p := retract (coords φ) (chartCovector a) (differential φ F) w ha hd hw
  have h : Restriction φ a ha F (map p (raw φ F)) := by
    apply chart_injective φ a ha
    rw [chart_inclusion, ← AlgHom.comp_apply, map_comp_map]
    exact push_retract _ _ _ _ ha hd hw (raw_tangent φ F)
  refine ⟨_, h, fun q hq => ?_⟩
  apply map_injective_of_leftInverse _ p (retract_left _ _ _ _ ha hd hw)
  rw [push_retract _ _ _ _ ha hd hw (raw_tangent φ F), ← chart_inclusion φ a ha F, ← hq,
    ← AlgHom.comp_apply, map_comp_map]
  rfl


include hF ha in
theorem restriction_criterion (hs : Isolated F) (hx : φ F = 0)
    (q : Ext R (fiberTangent φ a F)) (hq : Restriction φ a ha F q) (j : ℕ) :
    q^j = 0 ↔ equations F j ≤ RingHom.ker φ := by
  obtain ⟨w,hw⟩ := exists_normal φ hF hs a ha
  have hd := differential_euler φ hF
  rw [hx, smul_zero] at hd
  let p := retract (coords φ) (chartCovector a) (differential φ F) w ha hd hw
  have hi : Function.Injective (map (fiberTangent φ a F).subtype) :=
    map_injective_of_leftInverse _ p (retract_left _ _ _ _ ha hd hw)
  have he : map (fiberTangent φ a F).subtype q =
      map (LinearMap.ker (chartCovector (R := R) a)).subtype (ambientTensor φ a ha F) := by
    rw [← hq, ← AlgHom.comp_apply, map_comp_map]
    rfl
  rw [← ambient_criterion φ a ha, ← hi.eq_iff, map_pow, he, map_zero,
    ← map_pow, ← map_zero (map (LinearMap.ker (chartCovector (R := R) a)).subtype),
    (chart_injective φ a ha).eq_iff]

/-- Test the zero scheme in the ambient chart. Requiring vanishing
of F factors the test through the hypersurface. -/
def FiberZero (ha : coords φ a = 1) (G : Poly k m) (j : ℕ) : Prop :=
  φ G = 0 ∧ ∃ q, Restriction φ a ha G q ∧ q^j = 0

include hF ha in
theorem fiber_criterion (hs : Isolated F) (j : ℕ) :
    FiberZero φ a ha F j ↔ φ F = 0 ∧ equations F j ≤ RingHom.ker φ := by
  refine and_congr_right fun hx => ?_
  obtain ⟨q,hq,_⟩ := restriction_unique φ hF a ha hs hx
  exact ⟨fun ⟨r,hr,hz⟩ => (restriction_criterion φ hF a ha hs hx r hr j).mp hz,
    fun h => ⟨q,hq,(restriction_criterion φ hF a ha hs hx q hq j).mpr h⟩⟩

end NcCubic.Degeneracy
