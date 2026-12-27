/- The dense target opens are opens of actual maximal-rank fibres of the
weighted projective map. They carry leaves on the ambient space and on X. -/
module
public import NcCubic.PaperFibresDominantChart
public import NcCubic.PaperFibresDominantWeighted
public import NcCubic.PaperIntegrals

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Dominant
open MvPolynomial BlockRank Log Integrals
variable {k m n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}

def Ambient (F : Poly (k+1) m) (f : Potentials (k+1) m)
    (hf : ∀ s, (f s).IsHomogeneous 3) (b : WeightedSpace (k+1) m) : Prop :=
  (ambientFibre F f hf b).Nonempty ∧
  ∃ (x : Space (k+1) m) (hx : x ≠ 0), RegularAt F x ∧
    let p := Projectivization.mk ℂ x hx
    p ∈ ambientFibre F f hf b ∧
      SymplecticLeaf F f (connectedComponentIn (ambientFibre F f hf b) p)

def Restricted (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) (b : WeightedSpace k m) : Prop :=
  (cubicFibre F f hf b).Nonempty ∧
  ∃ (x : Space (k+1) m) (hx : x ≠ 0), eval x F = 0 ∧ RegularAt F x ∧
    let p := Projectivization.mk ℂ x hx
    p ∈ cubicFibre F f hf b ∧
      CubicLeaf hsum (connectedComponentIn (cubicFibre F f hf b) p)

/-- Both whole weighted bases and every affine presentation have a dense
principal open over which the maximal-rank part of the fibre is nonempty. -/
structure Images (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) : Prop where
  ambient : General (Ambient F f hf)
  cubic : General (Restricted hsum hf)
  ambientChart : ∀ (I : Type) [Fintype I] (B : Chart (k+1) m I),
    DenseOpen (fun z => Ambient F f hf (B.inclusion z))
  cubicChart : ∀ (I : Type) [Fintype I] (B : Chart k m I),
    DenseOpen (fun z => Restricted hsum hf (B.inclusion z))

variable {I : Type} [Fintype I] {hsum : F = ∑ s, part f s}
    {hf : ∀ s, (f s).IsHomogeneous 3}

theorem ambient_chart (hF : F.IsHomogeneous 3)
    (hl : Leaves n hsum hf) (B : Chart (k+1) m I) :
    DenseOpen (fun z => Ambient F f hf (B.inclusion z)) := by
  obtain ⟨_,hg,hs⟩ := hl.integrals.ambientChart I B
  have ha := general_chart B (weight_system hf) hg (.inl rfl)
    (fun x hx _ hr h => unrestricted B (weight_system hf) (hs x hx hr h).1)
  apply ha.mono
  rintro z ⟨x,hx,_,hr,hp,rfl⟩
  let b := B.inclusion (B.affine (system f) x)
  let p := Projectivization.mk ℂ x hx
  have h : p ∈ ambientFibre F f hf b :=
    ⟨B.projectiveMap_eq (weight_system hf) x hx hp,
      (rankAt_mk hF x hx).trans (regular_ranks hx hr).2⟩
  exact ⟨⟨p,h⟩,x,hx,hr,h,hl.ambient b p h⟩

theorem cubic_chart (hF : F.IsHomogeneous 3)
    (hi : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
    (hl : Leaves n hsum hf) (B : Chart k m I) :
    DenseOpen (fun z => Restricted hsum hf (B.inclusion z)) := by
  obtain ⟨_,hg,hs⟩ := hl.integrals.cubicChart I B
  have hn (x : Space (k+1) m) (hx : x ≠ 0) (_ : eval x F = 0) :
      differential F x ≠ 0 := by
    obtain ⟨v,hv⟩ := normal_exists hi x hx
    exact fun e => zero_ne_one ((e ▸ hv) : (0 : Module.Dual ℂ _) v = 1)
  have ha := general_chart B (weight_truncated hf) hg (.inr hn)
    (fun x hx hz hr h => (hs x hx hz hr h).1)
  apply ha.mono
  rintro z ⟨x,hx,hz,hr,hp,rfl⟩
  let b := B.inclusion (B.affine (truncated f) x)
  let p := Projectivization.mk ℂ x hx
  have he : eval p.rep F = 0 := by
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) x hx
    rw [show p = Projectivization.mk ℂ x hx from rfl,← ha]
    change eval ((a : ℂ) • x) F = 0
    rw [homogeneous_eval hF,hz,mul_zero]
  have h : p ∈ cubicFibre F f hf b :=
    ⟨he,B.projectiveMap_eq (weight_truncated hf) x hx hp,
      (restricted_rank F p.rep).trans ((rankAt_mk hF x hx).trans (regular_ranks hx hr).2)⟩
  exact ⟨⟨p,h⟩,x,hx,hz,hr,h,hl.cubic b p h⟩

omit [Fintype I] in
theorem general_of_chart {p : WeightedSpace k m → Prop} (B : Chart k m I)
    (h : DenseOpen (fun z => p (B.inclusion z))) : General p := by
  obtain ⟨d,H,hd,hH,hn,hx,hp,hq⟩ := of_chart B h
  refine ⟨d,H,hd,hH,hn,hx,?_,hq⟩
  intro z hz
  obtain ⟨hz',_,h⟩ := hp z hz
  exact ⟨hz',h⟩

theorem images (hF : F.IsHomogeneous 3)
    (hi : ∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0)
    (hl : Leaves n hsum hf) : Images hsum hf := by
  obtain ⟨_,_,⟨A⟩⟩ := hl.integrals.ambient.existence
  obtain ⟨_,_,⟨B⟩⟩ := hl.integrals.restricted.existence
  exact ⟨general_of_chart A (ambient_chart hF hl A),
    general_of_chart B (cubic_chart hF hi hl B),
    fun _ _ => ambient_chart hF hl,fun _ _ => cubic_chart hF hi hl⟩

end NcCubic.Paper.Fibres.Dominant
