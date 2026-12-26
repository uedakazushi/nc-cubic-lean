/- The actual stalks and their lengths. The closed point of each local
Artin summand is the unique point of that summand. -/
module
public import NcCubic.PaperThreefoldChart
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FermatThickening
open IsLocalRing
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev artin := CommRingCat.of T
abbrev component (_ : Root) := Spec artin
abbrev unionScheme := ∐ component

def decompose : unionScheme ≅ scheme Z :=
  asIso (sigmaSpec (fun _ : Root => artin)) ≪≫
    Scheme.Spec.mapIso chartIso.toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec _ _ (coordinate_degree Z (.inr 0)) Nat.one_pos).symm ≪≫
    eqToIso (congrArg Scheme.Opens.toScheme covers) ≪≫ Scheme.topIso _

theorem T_length : Module.length T T = 8 := by
  simpa using transverse_artin_length ℂ 1

theorem T_artinian : IsArtinianRing T := by
  have hn : Module.length T T ≠ ⊤ := by rw [T_length]; decide
  exact (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hn)).2

local instance artinLocal : IsLocalRing artin := transverse_local ℂ _

theorem singleton (x : Spec artin) : x = closedPoint artin := by
  have : IsArtinianRing artin := T_artinian
  exact PrimeSpectrum.ext ((IsLocalRing.isMaximal_iff artin).mp
    ((IsArtinianRing.isPrime_iff_isMaximal _).mp x.isPrime))

theorem length_congr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  rw [Module.length_eq_height,Module.length_eq_height]
  have he := Order.height_orderIso e.idealComapOrderIso ⊤
  rw [OrderIso.map_top] at he
  exact he

variable {Y : Scheme} (e : unionScheme ≅ Y)

def pointAt (r : Root) : Y := (Sigma.ι component r ≫ e.hom) (closedPoint artin)

theorem bijective : Function.Bijective (pointAt e) := by
  constructor
  · intro r s hrs
    have h : Sigma.ι component r (closedPoint artin) = Sigma.ι component s (closedPoint artin) :=
      e.hom.homeomorph.injective hrs
    exact congrArg Sigma.fst ((sigmaι_eq_iff component r s _ _).mp h)
  · intro y
    obtain ⟨x,rfl⟩ := e.hom.homeomorph.surjective y
    obtain ⟨⟨r,x⟩,rfl⟩ := (sigmaMk component).surjective x
    rw [sigmaMk_mk,singleton x]
    exact ⟨r,rfl⟩

def stalkIso (r : Root) : Y.presheaf.stalk (pointAt e r) ≅ artin :=
  let g := Sigma.ι component r ≫ e.hom
  let p : component r := closedPoint artin
  have hh : IsIso (g.stalkMap p) := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (show IsOpenImmersion g from inferInstance)).2 p
  @asIso _ _ _ _ _ hh ≪≫ stalkClosedPointIso artin

abbrev lengthAt (Y : Scheme) (y : Y) := Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y)

theorem length_eight (r : Root) : lengthAt Y (pointAt e r) = 8 :=
  (length_congr (stalkIso e r).commRingCatIsoToRingEquiv).trans T_length

theorem total_length : ∑ r, lengthAt Y (pointAt e r) = 24 := by
  simp only [length_eight,Finset.sum_const,Finset.card_univ,card_root]
  decide

structure ResidualData (Y : Scheme) : Prop where
  split : Nonempty (unionScheme ≅ Y)
  points : Nat.card Y = 3
  localRings : ∀ y : Y, Nonempty (Y.presheaf.stalk y ≅ artin) ∧ lengthAt Y y = 8
  total : ∃ f : Root ≃ Y, ∑ r, lengthAt Y (f r) = 24

theorem residual_data (e : unionScheme ≅ Y) : ResidualData Y := by
  let f := Equiv.ofBijective (pointAt e) (bijective e)
  refine ⟨⟨e⟩,?_,?_,⟨f,total_length e⟩⟩
  · rw [← Nat.card_congr f,Nat.card_eq_fintype_card,card_root]
  · intro y
    obtain ⟨r,rfl⟩ := (bijective e).surjective y
    exact ⟨⟨stalkIso e r⟩,length_eight e r⟩

end NcCubic.Paper.Threefold
