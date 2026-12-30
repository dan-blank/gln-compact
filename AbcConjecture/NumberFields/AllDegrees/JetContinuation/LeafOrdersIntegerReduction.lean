import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace LeafOrdersBase
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ}

theorem unif_comb {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    Unif fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hZ.comp (JetTheory.balanced_hom f hf)

theorem isFrame_one : IsFrame (1 : Matrix Unit Unit (Witt p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

theorem int_row (F : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : Witt p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZ (unif_comb hZ L ha) isFrame_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (unif_comb hZ L ha)] at h
  rw [h]
  rfl

end Rule

theorem eq_of_tendsNear (lim : NearLimit) {M : FiniteLengthSystem.{0} (Kb p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : TendsNear p x y) (hx' : TendsNear p x' y')
    (near : ∃ C : ℝ, ∀ᶠ D in atTop, Near (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := near
  obtain ⟨c', hc'⟩ := hx'
  have hy' : TendsNear p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end LeafOrdersBase

end AbcNumberFields.DegreeFree
