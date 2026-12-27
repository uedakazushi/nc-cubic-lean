/- The projective linear group in mixed (conjugation) coordinates.
Every mixed-coordinate principal open has a normalized GL lift. -/
module
public import NcCubic.PaperRelativeGroupFunctor
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family MvPolynomial
open RelativeGroup (Entry)
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev Vars (N : ℕ) := Entry N × Entry N
abbrev Tuple (N : ℕ) (A : Type) := Vars N → A
abbrev Poly (N : ℕ) := MvPolynomial (Vars N) ℂ

def forget (x : RelativeGroup.Tuple N A) : Tuple N A := fun t => x (.inl t)
def mixed (x : Tuple N A) (i j : Entry N) := x (i,j)
def raw (g : Change N A) : Tuple N A := forget (RelativeGroup.raw g)

omit [Algebra ℂ A] in
theorem mixed_raw (g : Change N A) (i j : Entry N) :
    mixed (raw g) i j = RelativeGroup.entry g true i * RelativeGroup.entry g false j := rfl

def relations (N : ℕ) : Ideal (Poly N) where
  carrier := {p | ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : Change N A), aeval (raw g) p = 0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' {p q} hp hq A _ _ g := by rw [map_add,hp A g,hq A g,add_zero]
  smul_mem' a p hp A _ _ g := by rw [smul_eq_mul,map_mul,hp A g,mul_zero]

abbrev RingOf (N : ℕ) := Poly N ⧸ relations N

def IsPoint (x : Tuple N A) := ∀ p ∈ relations N, aeval x p = 0

abbrev Point (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :=
  {x : Tuple N A // IsPoint x}

theorem raw_point (g : Change N A) : IsPoint (raw g) := fun _ hp => hp A g

theorem IsPoint.base {x : Tuple N A} (h : IsPoint x) (f : A →ₐ[ℂ] B) :
    IsPoint (f ∘ x) := by
  intro p hp
  rw [Function.comp_def,← comp_aeval,AlgHom.comp_apply]
  exact (congrArg f (h p hp)).trans (map_zero _)

theorem IsPoint.identity {x : Tuple N A} (h : IsPoint x) (p q : Poly N)
    (he : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (g : Change N B),
      aeval (raw g) p = aeval (raw g) q) :
    aeval x p = aeval x q := by
  have hm : p-q ∈ relations N := by
    intro B _ _ g
    rw [map_sub,he B g,sub_self]
  exact sub_eq_zero.mp ((map_sub (aeval x) p q).symm.trans (h _ hm))

def points (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    (RingOf N →ₐ[ℂ] A) ≃ Point N A where
  toFun f := ⟨fun i => f (Ideal.Quotient.mk (relations N) (X i)),by
    have he : aeval (R := ℂ) (fun i => f (Ideal.Quotient.mk (relations N) (X i))) =
        f.comp (Ideal.Quotient.mkₐ ℂ (relations N)) := by ext; simp
    intro p hp
    rw [he]
    change f (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ _ (aeval x.val) x.property
  left_inv f := by
    apply Ideal.Quotient.algHom_ext ℂ
    ext i
    exact aeval_X (R := ℂ) (fun i => f (Ideal.Quotient.mk (relations N) (X i))) i
  right_inv x := by
    apply Subtype.ext
    funext i
    exact aeval_X (R := ℂ) x.val i

theorem points_base (f : RingOf N →ₐ[ℂ] A) (g : A →ₐ[ℂ] B) :
    (points N B (g.comp f)).val = g ∘ (points N A f).val := rfl

end NcCubic.Paper.RelativePGL
