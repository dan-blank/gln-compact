import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Germs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.FormalGroupPoints
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}
set_option linter.unusedSectionVars false
namespace TowerGerms
open CMTypeData.TowerAvatar ArtinSoluble.C.Rec.Disc
open ResidueDiscFormalGroup (At Per Den)

variable (X n) in
def Tor : Submodule (Af k) (n → Af k) where
  carrier := zeroAt X.connᶜ
  zero_mem' _ _ _ := rfl
  add_mem' a b i w h := (congrArg₂ (· + ·) (a i w h) (b i w h)).trans (add_zero _)
  smul_mem' c _ a i w h := mul_eq_zero_of_right (c w) (a i w h)

variable [DecidableEq n] [DecidableEq n'] {F F' : (n → Af k) → ℂ_[p]} {G : (n × X.Φ → ℂ) → ℂ} {U : Set (n → Af k)} {r ε : ℝ}

def LatticeWithClosure.Λ (l : LatticeWithClosure X n) : OpenAddSubgroup (Tor X n) := ⟨l.S.toAddSubgroup.comap (Tor X n).subtype.toAddMonoidHom, l.isOpen.preimage continuous_subtype_val⟩

theorem LatticeWithClosure.pull (l : LatticeWithClosure X n) (h : At X.ι l.L 0 G) (A : Matrix n n' k) :
    (ex X fun z => G (mat X A *ᵥ z)) = fun x => ex X G (A.map (algebraMap k _) *ᵥ x) :=
  funext fun x => ex_eq (((tendsto_mulVec_fl A x).eventually (l.near _)).mono fun y m => by rw [mat_emb, l.val h.per m])

def LatticeWithClosure.hom (l : LatticeWithClosure X n) : l.ring →+* germs X n where
  toFun G := ⟨_, at_germ l.level.tors G.2⟩
  map_one' := Subtype.ext <| funext fun _ => ex_eq (by simp)
  map_zero' := Subtype.ext <| funext fun _ => ex_eq (by simp)
  map_mul' a b := Subtype.ext <| funext fun x => ex_eq ((l.near x).mono fun _ m => by simp [l.val (At.per a.2) m, l.val (At.per b.2) m])
  map_add' a b := Subtype.ext <| funext fun x => ex_eq ((l.near x).mono fun _ m => by simp [l.val (At.per a.2) m, l.val (At.per b.2) m])

section
variable (h : IsEv X ev)

variable (n) in
def hom : germs X n →ₐ[ℂ_[p]] (n → 𝔾.G) → ℂ_[p] where
  toFun F := ev n F.1
  map_one' := h.const 1
  map_zero' := h.const 0
  map_mul' a b := h.mul a.2 b.2
  map_add' a b := h.add a.2 b.2
  commutes' := h.const

variable (l : LatticeWithClosure X n)

def LatticeWithClosure.e : l.ring →+* (n → 𝔾.G) → ℂ_[p] := (TowerGerms.hom n h).toRingHom.comp l.hom

end

variable (h : IsUnif X Y ev) (l : LatticeWithClosure X n)

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
