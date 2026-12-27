/- Extension of determinantal invariance to arbitrary residue fields.
All entries involved lie in one finitely generated complex subalgebra
of the field, so vanishing can be checked on its complex points. -/
module
public import NcCubic.PaperRelativeRankInvariant

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial Family JacobiEquations RelativeGroup
variable {N d : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem Bound.specialize {P : Exterior N A} (f : A →ₐ[ℂ] B) :
    Bound (tensorBase f.toRingHom P) d ↔
      ∀ a b c : Fin (d+1) → Covector N, f (evaluate 0 P (minors a b c)) = 0 := by
  have he := evaluate_base 0 P f
  rw [map_zero] at he
  erw [Bound,← he]
  rfl

theorem Bound.transfer {P : Exterior N A} {x : Tuple N A} (f : A →ₐ[ℂ] B)
    (h : Bound (tensorBase f.toRingHom P) d) (hx : IsPoint (f ∘ x))
    (g : A →ₐ[ℂ] ℂ) (hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom) :
    Bound (tensorBase g.toRingHom P) d ∧ IsPoint (g ∘ x) := by
  refine ⟨(Bound.specialize g).mpr fun a b c => hk ((Bound.specialize f).mp h a b c),?_⟩
  intro p hp
  rw [Function.comp_def,← comp_aeval_apply]
  apply hk
  change f (aeval x p) = 0
  rw [comp_aeval_apply]
  exact hx p hp

theorem vanish_of_specialize {σ : Type} [Finite σ] [IsDomain A]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] A) (p : MvPolynomial σ ℂ)
    (h : ∀ g : MvPolynomial σ ℂ →ₐ[ℂ] ℂ,
      RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom → g p = 0) : f p = 0 := by
  let I := RingHom.ker f.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  change p ∈ I
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
  exact fun x hx => h (aeval x) (fun _ hp => hx _ hp)

theorem Bound.generic [NeZero N] {σ : Type} [Finite σ] [IsDomain A]
    (f : MvPolynomial σ ℂ →ₐ[ℂ] A) (P : Exterior N (MvPolynomial σ ℂ))
    (x : Tuple N (MvPolynomial σ ℂ))
    (h : Bound (tensorBase f.toRingHom P) d) (hx : IsPoint (f ∘ x)) :
    Bound (tensorBase f.toRingHom (tensor x P)) d := by
  rw [Bound.specialize]
  intro a b c
  apply vanish_of_specialize
  intro g hk
  obtain ⟨hp,hg⟩ := Bound.transfer f h hx g hk
  have ht : Bound (tensorBase g.toRingHom (tensor x P)) d := by
    rw [tensor_base]
    exact hp.complex ⟨g ∘ x,hg⟩
  exact (Bound.specialize g).mp ht a b c

set_option maxHeartbeats 650000 in
theorem Bound.domain [NeZero N] [IsDomain A] {P : Exterior N A} (h : Bound P d) (x : Point N A) :
    Bound (tensor x.val P) d := by
  let σ := Variables N ⊕ Vars N
  let R := MvPolynomial σ ℂ
  let T := (basis N R).equivFun.symm (fun s => X (Sum.inl s))
  let y : Tuple N R := fun k => X (Sum.inr k)
  let f : R →ₐ[ℂ] A := aeval (Sum.elim ((basis N A).equivFun P) x.val)
  have hp : tensorBase f.toRingHom T = P := by
    apply (basis N A).equivFun.injective
    funext s
    unfold tensorBase T
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact aeval_X (Sum.elim ((basis N A).equivFun P) x.val) (Sum.inl s)
  have hx : f.toRingHom ∘ y = x.val := funext fun k =>
    aeval_X (Sum.elim ((basis N A).equivFun P) x.val) (Sum.inr k)
  have hy : IsPoint (f.toRingHom ∘ y) := by rw [hx]; exact x.property
  have hu : Bound (tensorBase f.toRingHom T) d := by rw [hp]; exact h
  have ht := Bound.generic f T y hu hy
  rw [tensor_base,hp,hx] at ht
  exact ht

end NcCubic.Paper.Relative
