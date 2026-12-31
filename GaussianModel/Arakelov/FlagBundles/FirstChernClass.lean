import GaussianModel.Arakelov.FlagBundles.ChernRoots

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Function GaussianFoundations.Laurent RamanujanBound
open Weil (obj toH space segre)
variable {X Y Z : Factor} {S T : System X}

variable (X) in
abbrev Line := Σ Y, Morphism X Y

instance : Inhabited (Line X) := ⟨_, Weil.ident X⟩

theorem Free.exists_full (h : Free S) : ∃ (n : _) (f : Morphism X (space n)) (t : _ → Qbar), (∀ x, t x ≠ 0) ∧ ent (fun x => t x • (f x).1.rep) = S := by
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h.fg
  obtain rfl : ent (fun x j => Matrix.vecCons 0 v j x) = S := (congrArg _ (Matrix.range_cons 0 v)).trans (by simpa using e)
  obtain ⟨f, o⟩ := exists_morphism (Y := space n) h fun _ _ => False.elim
  choose t k using o
  exact ⟨n, f, t, fun x => left_ne_zero_of_smul ((funext (k x)).symm.trans_ne ((free_ent.1 h).2 x)), congrArg ent (funext₂ k).symm⟩

theorem Free.exists_gives (h : Free S) : ∃ (n : _) (f : Morphism X (space n)), Gives S f :=
  have ⟨n, f, t, z, e⟩ := h.exists_full; ⟨n, f, t, z, e ▸ mem_ent fun x => t x • (f x).1.rep⟩

theorem exists_power_and_line (S : System X) : ∃ (n : ℕ) (f : Line X), ((∃ n : ℕ, S = linear X ^ n) → S = linear X ^ n) ∧ (Free S → Gives S f.2) :=
  ⟨Classical.epsilon (S = linear X ^ ·), Classical.epsilon fun f => Gives S f.2, Classical.epsilon_spec,
    fun h => Classical.epsilon_spec (p := fun f : Line X => Gives S f.2) (have ⟨_, f, g⟩ := h.exists_gives; ⟨⟨_, f⟩, g⟩)⟩

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

def first (S : System X) : Λ (obj X).var γ := chernΛ γ (Classical.epsilon fun f => Gives S f.2)

end Arakelov.Flag
