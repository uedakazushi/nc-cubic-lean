/- Building an automorphism by giving mutually inverse operations on
points. This also gives comparison along arbitrary base change. -/
module
public import NcCubic.PaperAutModel

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Model
open AlgebraicGeometry CategoryTheory
open SchemeOrbit (Base)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

structure Operation (X T : Over Base) where
  act : ∀ {V : Over Base}, (V ⟶ X) → (V ⟶ T) → (V ⟶ X)
  natural : ∀ {V W : Over Base} (f : W ⟶ V) (x : V ⟶ X) (t : V ⟶ T),
    f ≫ act x t = act (f ≫ x) (f ≫ t)

variable {X S T U V : Over Base} (P : Model X T)

def run (q : Operation X T) : P.total ⟶ P.total :=
  P.join (q.act P.image P.param) P.param

theorem run_param (q : Operation X T) : P.run q ≫ P.param = P.param :=
  P.join_param _ _

theorem run_image (q : Operation X T) :
    P.run q ≫ P.image = q.act P.image P.param := P.join_image _ _

theorem run_inverse (q r : Operation X T)
    (h : ∀ {V : Over Base} (x : V ⟶ X) (t : V ⟶ T), r.act (q.act x t) t = x) :
    P.run q ≫ P.run r = 𝟙 _ := by
  apply P.equal
  · rw [Category.assoc,run_image,r.natural,run_image,run_param,h,Category.id_comp]
  · rw [Category.assoc,run_param,run_param,Category.id_comp]

def induce (q r : Operation X T)
    (h : ∀ {V : Over Base} (x : V ⟶ X) (t : V ⟶ T), r.act (q.act x t) t = x)
    (k : ∀ {V : Over Base} (x : V ⟶ X) (t : V ⟶ T), q.act (r.act x t) t = x) :
    P.group :=
  Aut.of (Over.isoMk
    (show P.total.left ≅ P.total.left from
      ⟨(P.run q).left,(P.run r).left,congrArg Over.Hom.left (P.run_inverse q r h),
        congrArg Over.Hom.left (P.run_inverse r q k)⟩)
    (congrArg Over.Hom.left (P.run_param q)))

theorem atPoint_induce (q r : Operation X T)
    (h : ∀ {V : Over Base} (x : V ⟶ X) (t : V ⟶ T), r.act (q.act x t) t = x)
    (k : ∀ {V : Over Base} (x : V ⟶ X) (t : V ⟶ T), q.act (r.act x t) t = x)
    (x : V ⟶ X) (t : V ⟶ T) :
    P.atPoint (P.induce q r h k) x t = q.act x t := by
  change P.join x t ≫ P.run q ≫ P.image = _
  rw [run_image,q.natural,join_image,join_param]

variable (Q : Model X S) (f : S ⟶ T)

def baseOperation (φ : P.group) : Operation X S where
  act x u := P.atPoint φ x (u ≫ f)
  natural i x u := by rw [atPoint_comp,Category.assoc]

def restrict (φ : P.group) : Q.group :=
  Q.induce (P.baseOperation f φ) (P.baseOperation f φ⁻¹)
    (by intros; dsimp only [baseOperation]; rw [← atPoint_mul,inv_mul_cancel,atPoint_one])
    (by intros; dsimp only [baseOperation]; rw [← atPoint_mul,mul_inv_cancel,atPoint_one])

theorem atPoint_restrict (φ : P.group) (x : V ⟶ X) (u : V ⟶ S) :
    Q.atPoint (P.restrict Q f φ) x u = P.atPoint φ x (u ≫ f) := by
  change Q.join x u ≫ Q.run (P.baseOperation f φ) ≫ Q.image = _
  rw [run_image,(P.baseOperation f φ).natural,join_image,join_param]
  rfl

theorem restrict_comp (R : Model X U) (g : U ⟶ S) (φ : P.group) :
    Q.restrict R g (P.restrict Q f φ) = P.restrict R (g ≫ f) φ := by
  apply R.ext
  intros
  rw [atPoint_restrict,atPoint_restrict,atPoint_restrict,Category.assoc]

end NcCubic.Paper.SchemeAut.Model
