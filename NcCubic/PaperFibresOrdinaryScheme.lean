/-
Copyright (c) 2026 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau

The local-fraction construction is adapted from Mathlib's
AlgebraicGeometry.ProjectiveSpectrum.Functor to reindexings that
need not preserve degree. In both directions the underlying
fraction in the usual localization remains unchanged.
-/
module
public import NcCubic.PaperFibresOrdinaryChange

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 ℬ : ℕ → σ} [GradedRing 𝒜] [GradedRing ℬ]

namespace Reindex
variable (h : Reindex 𝒜 ℬ) (g : Reindex ℬ 𝒜)

open ProjectiveSpectrum ProjectiveSpectrum.StructureSheaf

variable (U : Opens (ProjectiveSpectrum ℬ))

def pull (s : ∀ x : U, AtPrime ℬ x.1.1.1) (y : U.comap h.continuousMap) :
    AtPrime 𝒜 y.1.1.1 := g.transferHom _ (s ⟨h.onPoints y.1,y.2⟩)

theorem regular (s : ∀ x : U, AtPrime ℬ x.1.1.1)
    (hs : (isLocallyFraction ℬ).pred s) :
    (isLocallyFraction 𝒜).pred (h.pull g U s) := by
  rintro ⟨p,hp⟩
  obtain ⟨V,hpV,iVU,j,a,b,hb,he⟩ := hs ⟨h.onPoints p,hp⟩
  refine ⟨V.comap h.continuousMap,hpV,homOfLE (fun _ e => iVU.le e),
    g.degree j,⟨a,g.mem a.property⟩,⟨b,g.mem b.property⟩,
    fun x => hb ⟨h.onPoints x.1,x.2⟩,?_⟩
  intro x
  apply val_injective
  exact (g.transferHom_val _).trans
    (congrArg HomogeneousLocalization.val (he ⟨h.onPoints x.1,x.2⟩))

def sections : (Proj.structureSheaf ℬ).1.obj (.op U) →+*
    (Proj.structureSheaf 𝒜).1.obj (.op (U.comap h.continuousMap)) where
  toFun s := ⟨h.pull g U s.1,h.regular g U _ s.2⟩
  map_one' := Subtype.ext (funext fun _ => map_one (g.transferHom _))
  map_zero' := Subtype.ext (funext fun _ => map_zero (g.transferHom _))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (g.transferHom _) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (g.transferHom _) _ _)

theorem sections_cancel (W : Opens (ProjectiveSpectrum 𝒜)) :
    CommRingCat.ofHom (g.sections h W) ≫
      CommRingCat.ofHom (h.sections g (W.comap g.continuousMap)) =
      𝟙 ((Proj.structureSheaf 𝒜).1.obj (.op W)) := by
  ext s : 2
  apply Subtype.ext
  funext p
  exact h.transfer_cancel g _

def sectionIso (W : Opens (ProjectiveSpectrum ℬ)) :
    (Proj.structureSheaf ℬ).1.obj (.op W) ≅
      (Proj.structureSheaf 𝒜).1.obj (.op (W.comap h.continuousMap)) where
  hom := CommRingCat.ofHom (h.sections g W)
  inv := CommRingCat.ofHom (g.sections h (W.comap h.continuousMap))
  hom_inv_id := g.sections_cancel h W
  inv_hom_id := h.sections_cancel g (W.comap h.continuousMap)

def topIso : ProjectiveSpectrum.top 𝒜 ≅ ProjectiveSpectrum.top ℬ where
  hom := TopCat.ofHom h.continuousMap
  inv := TopCat.ofHom g.continuousMap
  hom_inv_id := rfl
  inv_hom_id := rfl

set_option backward.isDefEq.respectTransparency.types false in
def sheafIso : Proj.toSheafedSpace 𝒜 ≅ Proj.toSheafedSpace ℬ :=
  SheafedSpace.isoMk <| PresheafedSpace.isoOfComponents (h.topIso g)
    (NatIso.ofComponents (fun W => h.sectionIso g W.unop) (by intros; rfl)).symm

def iso : AlgebraicGeometry.Proj 𝒜 ≅ AlgebraicGeometry.Proj ℬ :=
  Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso
    (LocallyRingedSpace.isoOfSheafedSpaceIso (h.sheafIso g))

theorem iso_apply (x : ProjectiveSpectrum 𝒜) :
    (h.iso g).hom x = h.onPoints x := rfl

end Reindex
end NcCubic.Paper.Fibres.Weighted
