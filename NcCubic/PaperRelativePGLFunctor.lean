/- Functorial projective linear transformations over any complex
algebra. The projection from the weighted group forgets both third
tensor powers. -/
module
public import NcCubic.PaperRelativePGLLaw

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family ProjectiveAut MvPolynomial
open RelativeGroup (ext_local)
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
theorem ext_tuple {x y : Tuple N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      f ∘ x = f ∘ y) : x = y :=
  funext fun i => ext_local fun B _ _ _ f => congrFun (h B f) i

theorem isPoint_local {x : Tuple N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      IsPoint (f ∘ x)) : IsPoint x := by
  intro p hp
  apply ext_local
  intro B _ _ _ f
  rw [comp_aeval_apply,map_zero]
  exact h B f p hp

theorem IsPoint.mul (hN : 0 < N) {x y : Tuple N A} (hx : IsPoint x) (hy : IsPoint y) :
    IsPoint (compose x y) := by
  apply isPoint_local
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := (hx.base f).lift_local hN
  obtain ⟨k,hk⟩ := (hy.base f).lift_local hN
  change IsPoint (f.toRingHom ∘ compose x y)
  rw [compose_base]
  change IsPoint (compose (f ∘ x) (f ∘ y))
  rw [← hg,← hk,← raw_mul]
  exact raw_point _

theorem IsPoint.inv (hN : 0 < N) {x : Tuple N A} (hx : IsPoint x) :
    IsPoint (inverse x) := by
  apply isPoint_local
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := (hx.base f).lift_local hN
  change IsPoint (f.toRingHom ∘ inverse x)
  rw [inverse_base]
  change IsPoint (inverse (f ∘ x))
  rw [← hg,← raw_inv]
  exact raw_point _

variable {B D : Type} [CommRing B] [CommRing D]
  [Algebra ℂ B] [Algebra ℂ D]

namespace Point

def change (g : Change N A) : Point N A := ⟨raw g,raw_point _⟩

theorem exists_change [IsLocalRing A] (hN : 0 < N) (x : Point N A) :
    ∃ g : Change N A, change g = x := by
  obtain ⟨g,hg⟩ := x.property.lift_local hN
  exact ⟨g,Subtype.ext hg⟩

def base (f : A →ₐ[ℂ] B) (x : Point N A) : Point N B := ⟨f ∘ x.val,x.property.base f⟩

theorem base_change (f : A →ₐ[ℂ] B) (g : Change N A) :
    base f (change g) = change (Change.base f.toRingHom g) :=
  Subtype.ext (raw_base _ _).symm

theorem base_comp (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] D) (x : Point N A) :
    base g (base f x) = base (g.comp f) x := rfl

theorem ext {x y : Point N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      base f x = base f y) : x = y :=
  Subtype.ext <| ext_tuple fun B _ _ _ f => congrArg Subtype.val (h B f)

instance : One (Point N A) := ⟨change 1⟩

theorem base_one (f : A →ₐ[ℂ] B) : base f (1 : Point N A) = 1 := by
  change base f (change 1) = change 1
  rw [base_change,map_one]

variable [NeZero N]
instance : Mul (Point N A) :=
  ⟨fun x y => ⟨compose x.val y.val, x.property.mul (Nat.pos_of_ne_zero (NeZero.ne N)) y.property⟩⟩
instance : Inv (Point N A) :=
  ⟨fun x => ⟨inverse x.val,x.property.inv (Nat.pos_of_ne_zero (NeZero.ne N))⟩⟩

theorem base_mul (f : A →ₐ[ℂ] B) (x y : Point N A) :
    base f (x*y) = base f x * base f y := Subtype.ext (compose_base f.toRingHom _ _)
theorem base_inv (f : A →ₐ[ℂ] B) (x : Point N A) :
    base f x⁻¹ = (base f x)⁻¹ := Subtype.ext (inverse_base f.toRingHom _)
theorem change_mul (g h : Change N A) : change (g*h) = change g * change h :=
  Subtype.ext (raw_mul _ _)
theorem change_inv (g : Change N A) : change g⁻¹ = (change g)⁻¹ :=
  Subtype.ext (raw_inv _)

theorem lift [IsLocalRing A] (x : Point N A) : ∃ g : Change N A, change g = x :=
  exists_change (Nat.pos_of_ne_zero (NeZero.ne N)) x

instance : Group (Point N A) where
  mul_assoc x y z := by
    apply ext
    intro B _ _ _ f
    obtain ⟨g,hg⟩ := lift (base f x)
    obtain ⟨h,hh⟩ := lift (base f y)
    obtain ⟨k,hk⟩ := lift (base f z)
    simp only [base_mul,← hg,← hh,← hk,← change_mul,mul_assoc]
  one_mul x := by
    apply ext
    intro B _ _ _ f
    obtain ⟨g,hg⟩ := lift (base f x)
    rw [base_mul,base_one,← hg]
    exact (change_mul 1 g).symm.trans (congrArg change (one_mul g))
  mul_one x := by
    apply ext
    intro B _ _ _ f
    obtain ⟨g,hg⟩ := lift (base f x)
    rw [base_mul,base_one,← hg]
    exact (change_mul g 1).symm.trans (congrArg change (mul_one g))
  inv_mul_cancel x := by
    apply ext
    intro B _ _ _ f
    obtain ⟨g,hg⟩ := lift (base f x)
    rw [base_mul,base_inv,base_one,← hg,← change_inv,← change_mul,inv_mul_cancel]
    rfl

def quotient (N : ℕ) [NeZero N] (A : Type) [CommRing A] [Algebra ℂ A] :
    Change N A →* Point N A where
  toFun := change
  map_mul' := change_mul
  map_one' := rfl

def map (N : ℕ) [NeZero N] (f : A →ₐ[ℂ] B) : Point N A →* Point N B where
  toFun := base f
  map_mul' := base_mul f
  map_one' := base_one f

theorem change_eq_iff (g h : Change N A) :
    change g = change h ↔ project g = project h :=
  Subtype.ext_iff.trans (raw_eq_iff (Nat.pos_of_ne_zero (NeZero.ne N)) _ _)

end Point

variable [NeZero N] {B : Type} [CommRing B] [Algebra ℂ B]

def projection (N : ℕ) [NeZero N] (A : Type) [CommRing A] [Algebra ℂ A] :
    RelativeGroup.Point N A →* Point N A where
  toFun x := ⟨forget x.val,by
    apply isPoint_local
    intro B _ _ _ f
    obtain ⟨g,hg⟩ := RelativeGroup.Point.lift (RelativeGroup.Point.base f x)
    have he : f ∘ forget x.val = raw g := congrArg (fun z : RelativeGroup.Point N B => forget z.val) hg.symm
    rw [he]
    exact raw_point g⟩
  map_mul' _ _ := rfl
  map_one' := rfl

theorem projection_change (g : Change N A) :
    projection N A (RelativeGroup.Point.change g) = Point.change g := rfl

theorem projection_base (f : A →ₐ[ℂ] B) (x : RelativeGroup.Point N A) :
    projection N B (RelativeGroup.Point.base f x) = Point.base f (projection N A x) := rfl

end NcCubic.Paper.RelativePGL
