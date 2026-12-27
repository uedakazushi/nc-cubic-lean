/- The H-stabilizer of an equation on arbitrary test algebras. Local
lifts admit a common gauge because the projective stabilizer is finite. -/
module
public import NcCubic.PolarRelativeLift
public import NcCubic.PolarRelativePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open Family RelativeGroup ProjectiveAut
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open RelativeAction
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
variable [NeZero N]

section Algebra
variable (E : Equation N A)

theorem change_of_lift (p : group E) (g : Change N A)
    (hg : g ∈ stabilizer E) (hp : project g = p.val) :
    Point.change (lift E p) = Point.change g :=
  (Point.change_eq_iff _ _).mpr ((project_eq E (Nat.pos_of_ne_zero (NeZero.ne N))
    (lift_mem E p) hg).mp ((project_lift E p).trans hp.symm))

def embed : group E →* Point N A where
  toFun p := Point.change (lift E p)
  map_one' := change_of_lift E 1 1 (stabilizer E).one_mem (map_one _)
  map_mul' p q :=
    (change_of_lift E _ _ ((stabilizer E).mul_mem (lift_mem E p) (lift_mem E q))
      (by rw [map_mul,project_lift,project_lift]; rfl)).trans (Point.change_mul _ _)

theorem embed_injective : Function.Injective (embed E) := by
  intro p q h
  apply Subtype.ext
  rw [← project_lift E p,← project_lift E q]
  exact (project_eq E (Nat.pos_of_ne_zero (NeZero.ne N))
    (lift_mem E p) (lift_mem E q)).mpr ((Point.change_eq_iff _ _).mp h)

theorem embed_change (g : Change N A) (hg : g ∈ stabilizer E) :
    embed E ⟨project g, g,hg,rfl⟩ = Point.change g :=
  change_of_lift E _ _ hg rfl

theorem embed_base (f : A →ₐ[ℂ] B) (p : group E) (D : Equation N B) (q : group D)
    (he : (E.base f.toRingHom).form = D.form)
    (hp : Matrix.ProjGenLinGroup.map f.toRingHom p.val = q.val) :
    Point.base f (embed E p) = embed D q := by
  have h := base_mem E f.toRingHom (lift_mem E p)
  rw [Equation.ext he] at h
  change Point.base f (Point.change (lift E p)) = _
  rw [Point.base_change]
  exact (change_of_lift D q _ h ((congrArg (Matrix.ProjGenLinGroup.map f.toRingHom)
    (project_lift E p)).trans hp)).symm

end Algebra

variable (F : Equation N ℂ)

theorem change_fixes (g : Change N A) :
    Point.change g • fixedCubic F A = fixedCubic F A ↔
      g ∈ stabilizer (F.base (algebraMap ℂ A)) := by
  rw [Subtype.ext_iff,Cubic.change]
  rfl

theorem embed_fixes (p : group (F.base (algebraMap ℂ A))) :
    embed _ p • fixedCubic F A = fixedCubic F A :=
  (change_fixes F _).mpr (lift_mem _ p)

theorem lift_fixes (x : Point N A) (h : x • fixedCubic F A = fixedCubic F A) :
    ∃ g : Change N A, Point.change g = x := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  apply lift_of_local (gauge F hN)
  intro D _ _ _ f
  obtain ⟨g,hg⟩ := Point.lift (Point.base f x)
  have he := congrArg (Cubic.base f) h
  rw [Cubic.base_smul,fixedCubic_base,← hg,change_fixes] at he
  obtain ⟨u,k,hk⟩ := exists_normalized _ _ _ he
    (measure_unit F _ (gauge_ne F hN) hN g he)
  exact ⟨k.val, ((Point.change_eq_iff g k.val).mpr ⟨u,hk.symm⟩).symm.trans hg,k.property.2⟩

theorem embed_range (x : Point N A) :
    x • fixedCubic F A = fixedCubic F A ↔
      ∃ p : group (F.base (algebraMap ℂ A)), embed _ p = x := by
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := lift_fixes F x h
    exact ⟨_,embed_change _ g ((change_fixes F g).mp h)⟩
  · rintro ⟨p,rfl⟩
    exact embed_fixes F p

end NcCubic.Paper.RelativeFibre
