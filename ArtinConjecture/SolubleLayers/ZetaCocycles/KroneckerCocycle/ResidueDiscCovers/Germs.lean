import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.IntegerAction
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {F F' : (n → Af k) → ℂ_[p]} {L : Submodule ℤ (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {U : Set (n → Af k)} {r ε : ℝ}
set_option linter.unusedSectionVars false
namespace TowerGerms
open CMTypeData.TowerAvatar
open ResidueDiscFormalGroup (At Per Den)

variable (X n) in
def et : Filter (n → Af k) where
  sets := {s | ∃ U, X.IsTube U ∧ 0 ∈ U ∧ ∀ x ∈ U ∩ zeroAt X.conn, x ∈ s}
  univ_sets := by
    obtain ⟨c, h⟩ := ResidueDiscFormalGroup.exists_tube X.ι (ResidueDiscFormalGroup.zero_tors (L := stdLat X.Φ n))
    exact ⟨_, ⟨_, X.isLevel_std.tors, c, rfl⟩, by simpa [h] using CMTypeData.co_mem_tube X.isLevel_std.tors c 0, by simp⟩
  sets_of_superset := fun ⟨U, a, b, c⟩ h => ⟨U, a, b, fun x m => h (c x m)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.inter a', ⟨b, b'⟩, fun x m => ⟨c x ⟨m.1.1, m.2⟩, c' x ⟨m.1.2, m.2⟩⟩⟩

theorem et_core : U ∩ zeroAt X.conn ⊆ X.core U := fun _ h => ⟨h.1, fun i w m => h.2 i w m.1⟩

theorem germ_of (t : X.IsTube U) (z : 0 ∈ U) (h : X.IsLimit U F) : Germ X F := ⟨U, t, z, limit_mono h Set.inter_subset_left fun _ _ => rfl⟩

theorem germ_sec {R} (t : X.IsTube U) (z : 0 ∈ U) (h : F ∈ X.sec R U) : Germ X F := ⟨U, t, z, limit_mono h.1 et_core fun _ _ => rfl⟩

theorem germ_both : Germ X F → Germ X F' → Germ X (F + F') ∧ Germ X (F * F') := fun ⟨U, a, b, c⟩ ⟨U', a', b', c'⟩ =>
  have c : X.IsLimit (U ∩ U' ∩ zeroAt X.conn) F := limit_mono c (fun _ m => ⟨m.1.1, m.2⟩) fun _ _ => rfl
  have c' : X.IsLimit (U ∩ U' ∩ zeroAt X.conn) F' := limit_mono c' (fun _ m => ⟨m.1.2, m.2⟩) fun _ _ => rfl
  ⟨⟨_, a.inter a', ⟨b, b'⟩, c.add c'⟩, _, a.inter a', ⟨b, b'⟩, c.mul c'⟩

variable (X n) in
def germs : Subalgebra ℂ_[p] ((n → Af k) → ℂ_[p]) where
  carrier := {F | Germ X F}
  mul_mem' a b := (germ_both a b).2
  add_mem' a b := (germ_both a b).1
  algebraMap_mem' _ := let ⟨_, t, z, _⟩ := (et X n).univ_mem; germ_sec t z (t.const_mem (R := ⊤) trivial)

theorem zero_tube (t : tors L = X.M n) {c : Chart X.ι L} : 0 ∈ X.tube c ↔ 0 ∈ c.tube := by simpa using CMTypeData.co_mem_tube t c 0

theorem ex_eq {x z} (h : ∀ᶠ y in fl X x, z = X.ι (G (emb X.Φ y))) : ex X G x = z := (tendsto_const_nhds.congr' h).limUnder_eq

theorem at_germ (t : tors L = X.M n) : At X.ι L 0 G → Germ X (ex X G) := fun ⟨_, c, z, d⟩ =>
  germ_of ⟨_, t, c, rfl⟩ ((zero_tube t).2 z) (Reg.alg_ex ⟨_, t, d.isFn.isReg⟩ t le_rfl).limit

variable (X n) in
structure LatticeWithClosure where
  S : Submodule (𝓞 k) (n → Af k)
  compact : IsCompact (S : Set (n → Af k))
  isOpen : IsOpen (S : Set (n → Af k))
  L : Submodule ℤ (n × X.Φ → ℂ)
  level : X.IsLevel L
  mem : ∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ S
  conn : ∀ x, X.IsConn L x ↔ ∃ z ∈ S, X.co x - z ∈ zeroAt X.connᶜ

instance (l : LatticeWithClosure X n) : ResidueDiscFormalGroup.Gd X.ι l.L := ResidueDiscFormalGroup.gd X l.level.lat l.level.tors

namespace LatticeWithClosure
variable (l : LatticeWithClosure X n)

theorem near (x) : ∀ᶠ y in fl X x, X.co y - x ∈ l.S :=
  (tendsto_sub_nhds_zero_iff.2 tendsto_comap).eventually_mem (l.isOpen.mem_nhds l.S.zero_mem)

theorem val (h : Per l.L G) {x y} (m : X.co y - x ∈ l.S) : ex X G x = X.ι (G (emb X.Φ y)) :=
  ex_eq ((l.near x).mono fun y' m' => congrArg _ (h.eq (by rw [← map_sub, l.mem]; simpa using sub_mem m m')))

end LatticeWithClosure

namespace LatticeWithClosure
variable (l : LatticeWithClosure X n)

def ring : Subring ((n × X.Φ → ℂ) → ℂ) := (ResidueDiscFormalGroup.stalkAt X.ι (ResidueDiscFormalGroup.zero_tors (L := l.L))).toSubring

end LatticeWithClosure

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
