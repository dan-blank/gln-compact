import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.FourierTaylorExpansion
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open CMTypeData.TowerAvatar (fl mat)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L : Submodule ℤ (n × X.Φ → ℂ)} {G G' : (n × X.Φ → ℂ) → ℂ} {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn)
  {F F' : (n → Af k) → ℂ_[p]} {U : Set (n → Af k)} {r ε : ℝ}

theorem zero_tube (t : tors L = X.M n) {c : Chart X.ι L} : 0 ∈ X.tube c ↔ 0 ∈ c.tube := by simpa only [map_zero] using CMTypeData.co_mem_tube t c 0

variable (X n) in
def W : Filter ((n → Af k) × (n → k)) where
  sets := {s | ∃ U, X.IsTube U ∧ 0 ∈ U ∧ ∀ u ∈ U ∩ zeroAt X.conn, ∀ᶠ y in fl X u, (u, y) ∈ s}
  univ_sets := let ⟨c, h⟩ := ResidueDiscFormalGroup.exists_tube X.ι (L := stdLat X.Φ n) ResidueDiscFormalGroup.zero_tors
    ⟨_, ⟨_, X.isLevel_std.tors, c, rfl⟩, (zero_tube X.isLevel_std.tors).2 h, fun _ _ => univ_mem⟩
  sets_of_superset := fun ⟨U, a, b, h⟩ le => ⟨U, a, b, fun u m => (h u m).mono fun _ k => le k⟩
  inter_sets := fun ⟨_, a, b, h⟩ ⟨_, a', b', h'⟩ => ⟨_, a.inter a', ⟨b, b'⟩, fun u m => (h u ⟨m.1.1, m.2⟩).and (h' u ⟨m.1.2, m.2⟩)⟩

variable (X) in
def App (F : (n → Af k) → ℂ_[p]) (ε : ℝ) (G : (n × X.Φ → ℂ) → ℂ) : Prop := G ∈ A X n ∧ ∀ᶠ w in W X n, ‖F w.1 - X.ι (G (emb X.Φ w.2))‖ ≤ ε

def ev (F : (n → Af k) → ℂ_[p]) (x : n → 𝔾.G) : ℂ_[p] := Classical.epsilon fun v => ∀ ε > 0, ∀ G, App X F ε G → ‖v - val Y x G‖ ≤ ε

end ArtinSoluble.Z.K.ResidueDiscCover.FT
