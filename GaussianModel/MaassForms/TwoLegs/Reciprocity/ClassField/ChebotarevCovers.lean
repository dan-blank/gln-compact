import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PrimeIdealClasses
import GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z Z' : Flow} {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {M : Cover Θ Z'} {E : SubField L} {z : Z} {ε : ℝ}

@[simp] theorem phase_real (t) : Z.phase (Z.real t) = 1 := by simp [Flow.phase_apply, ← Z.real_add]

variable [Sheaves L] [Places L]

variable (N) in
structure Frob (x : PrimePlace L) (u : Z) : Prop where
  period : u ∈ N.act.periods x.2
  pos : Z.pos u = Real.log x.1

theorem Frob.map {x f} (h : Frob N x z) (r : Restricts N M f) : Frob M x (f z) := ⟨r.periods h.1, (r.pos_eq z).trans h.2⟩

variable [HasCopies L]

variable (N) in
theorem exists_lie_sub {V : Set Z} (h : V ∈ 𝓝 1) : ∃ (Z' : Flow) (M : Cover Θ Z') (f : Z.Hom Z'), Z'.Lie ∧ Restricts N M f.1 ∧ (∀ g, f g = 1 → g ∈ V) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → (∀ g, f g = 1 → N.act g X = X) → M.field X := by
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom h
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  exact ⟨Z', M, f, lie, ⟨fun _ _ _ m => (mem.1 m).1, f.surjective, f.pos_map, act⟩, ker, fun a b => mem.2 ⟨a, b⟩⟩

variable {θ : Classes Θ.primes Y} (s : Spread θ) {c d : Y}

namespace Spread

variable (N) in
def rel : Subgroup (Z × Y) where
  carrier := {p | Z.pos p.1 = Y.pos p.2 ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), classField θ X → N.field X → N.act p.1 X = s.act p.2 X}
  one_mem' := ⟨by simp, fun _ _ _ a b => (N.act.one_apply b).trans (s.act.one_apply a).symm⟩
  mul_mem' {p _} h k := ⟨by simp [h.1, k.1], fun _ _ X a b => by
    rw [Prod.fst_mul, N.act.mul_apply _ _ b, k.2 _ _ (h.2 _ X a b ▸ s.act.mem _ a) (N.act.mem _ b), h.2 _ X a b, s.act.apply_apply _ _ a]; rfl⟩
  inv_mem' {p} h := ⟨by simp [h.1], fun _ _ X a b => by
    obtain ⟨w, -, e⟩ := Square.exists_act_eq (le_inf le_classField N.le) inf_le_right ((s.act p.2⁻¹).restrict inf_le_left) (fun _ _ _ => s.act.const _) (s.act_theta _)
    have m : N.field (s.act p.2⁻¹ X) := (show N.act w X = s.act p.2⁻¹ X from e ⟨a, b⟩) ▸ N.act.mem w b
    simpa [m, a, Acts.one_apply] using congrArg (N.act p.1⁻¹ ·) (h.2 _ _ (s.act.mem _ a) m).symm⟩

end Spread
end Maass.Legs.ReciprocityClassField.ClassField
