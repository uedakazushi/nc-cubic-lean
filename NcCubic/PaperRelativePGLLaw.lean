/- The group law of PGL and the kernel of the GL cover. -/
module
public import NcCubic.PaperRelativePGLLift
public import NcCubic.PaperFixedGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family ProjectiveAut
open RelativeGroup (Entry entry direct)
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

def compose (x y : Tuple N A) : Tuple N A := fun (i,j) =>
  ∑ a, ∑ b, mixed x (i.1,a) (j.1,b) * mixed y (a,i.2) (b,j.2)

def inverse (x : Tuple N A) : Tuple N A := fun (i,j) => mixed x j.swap i.swap

theorem compose_base (f : A →+* B) (x y : Tuple N A) :
    f ∘ compose x y = compose (f ∘ x) (f ∘ y) := by
  funext ⟨i,j⟩
  simp only [Function.comp_apply,compose,map_sum,map_mul,mixed]

theorem inverse_base (f : A →+* B) (x : Tuple N A) :
    f ∘ inverse x = inverse (f ∘ x) := rfl

theorem raw_mul (g h : Change N A) : raw (g*h) = compose (raw g) (raw h) :=
  congrArg forget (RelativeGroup.raw_mul g h)

theorem raw_inv (g : Change N A) : raw g⁻¹ = inverse (raw g) :=
  congrArg forget (RelativeGroup.raw_inv g)

theorem raw_base (g : Change N A) (f : A →+* B) :
    raw (Change.base f g) = f ∘ raw g := congrArg forget (RelativeGroup.raw_base g f)

theorem raw_fst {g h : Change N A} (e : g.1 = h.1) : raw g = raw h := by
  funext ⟨i,j⟩
  change mixed (raw g) i j = mixed (raw h) i j
  simp only [mixed_raw,entry,direct,e]

theorem raw_one_iff (hN : 0 < N) (g : Change N A) :
    raw g = raw 1 ↔ ∃ u : Aˣ, scalar N u = g.1 := by
  constructor
  · intro hg
    let a : Entry N := (⟨0,hN⟩,⟨0,hN⟩)
    have hm (i : Entry N) :
        entry g true i * entry g false a = if i.1 = i.2 then 1 else 0 := by
      rw [← mixed_raw,hg,mixed_raw]
      simp [entry,direct,a,Matrix.one_apply]
    have hu : entry g true a * entry g false a = 1 := by simp [hm,a]
    let u : Aˣ := ⟨_,_,hu,(mul_comm _ _).trans hu⟩
    refine ⟨u,Units.ext ?_⟩
    ext i j
    change (scalar N u).val i j = entry g true (i,j)
    rw [scalar_entry]
    apply (u⁻¹).isUnit.mul_right_cancel
    rw [show (↑u⁻¹ : A) = entry g false a from rfl,hm]
    split <;> simp [show (u : A) = entry g true a from rfl,hu]
  · rintro ⟨u,hu⟩
    exact (raw_fst (h := Change.center N u) hu.symm).trans
      (congrArg forget (RelativeGroup.raw_center u))

theorem raw_eq_iff (hN : 0 < N) (g h : Change N A) :
    raw g = raw h ↔ project g = project h := by
  change _ ↔ Matrix.ProjGenLinGroup.mk g.1 = Matrix.ProjGenLinGroup.mk h.1
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (raw_one_iff hN (g⁻¹*h)).mp
      (by rw [raw_mul,← he,← raw_mul,inv_mul_cancel])
    exact ⟨u,by change scalar N u = g.1⁻¹ * h.1 at hu; rw [hu,mul_inv_cancel_left]⟩
  · rintro ⟨u,hu⟩
    exact (congrArg forget (RelativeGroup.raw_mul_center g u)).symm.trans
      (raw_fst hu)

end NcCubic.Paper.RelativePGL
