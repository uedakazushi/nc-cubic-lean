/- A chart p-form whose pullback evaluates to zero on the cone is zero.
This uses projectivity of the module of Kähler differentials,
not a freeness assumption on the affine chart. -/
module

public import NcCubic.PaperVanishingDual

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open AlgebraicGeometry exteriorPower
variable {r n p : ℕ} {Z : Variety r n} (a : Idx r)

def vectorArgs (x : Z.Point) (ha : x.coord a ≠ 0) (h : x.coord a = 1)
    (l : Fin p → Z.Cov a) : Z.Args p :=
  ⟨x,fun i => pointVector x a ha (l i),fun i => pointVector_tangent x a ha h (l i)⟩

theorem probe_pair {R : Type} [CommRing R] {k : ℂ →+* R} (P : Probe k p)
    (l : Fin p → Module.Dual R (Omega k))
    (he : ∀ i f, (P.jet i f).snd = P.ev (l i (LowTwist.d k f))) (w : Forms k p) :
    P.value w = P.ev (pairingDual R (Omega k) p (ιMulti _ _ l) w) := by
  induction w using forms_induction k p with
  | base f =>
    rw [Probe.value_wedge,wedge,pairingDual_ιMulti_ιMulti,RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact he j (f i)
  | zero => rw [map_zero,map_zero,map_zero]
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | smul c v hv => rw [Probe.value_smul,map_smul,smul_eq_mul,map_mul,hv]

theorem probe_pairing (w : Z.chartForms a p) (x : Z.Point) (ha : x.coord a ≠ 0)
    (h : x.coord a = 1) (l : Fin p → Z.Cov a) :
    (probe (vectorArgs a x ha h l) a ha).value w =
      cEv x a ha (pairingDual (Z.R a) (Omega (Z.kMap a)) p (ιMulti _ _ l) w) :=
  probe_pair (probe (vectorArgs a x ha h l) a ha) l
    (fun j => pointVector_jet x a ha h (l j)) w

theorem chart_detect (w : Z.chartForms a p)
    (h : ∀ (u : Z.Args p) (ha : u.x.coord a ≠ 0), (probe u a ha).value w = 0) : w = 0 := by
  let := (Z.kMap a).toAlgebra
  have := Z.smooth
  have : Algebra.Smooth ℂ (Z.R a) := Geometry.AffineSmoothness.sections_smooth
    Z.proj (Z.U a) (Z.affine a)
  have : Module.Projective (Z.R a) (Omega (Z.kMap a)) :=
    inferInstanceAs (Module.Projective (Z.R a) (KaehlerDifferential ℂ (Z.R a)))
  have : Module.Finite (Z.R a) (Omega (Z.kMap a)) :=
    inferInstanceAs (Module.Finite (Z.R a) (KaehlerDifferential ℂ (Z.R a)))
  apply pairing_detect
  intro l
  apply cEv_detect a
  intro x ha hx
  exact (probe_pairing a w x ha hx l).symm.trans (h _ ha)

end NcCubic.Paper.LowTwist.Variety
