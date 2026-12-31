import GaussianModel.SteinbergRankThree.Surface.Extension.Restriction
import GaussianModel.SteinbergRankThree.Surface.Extension.Flatness
import GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings
import GaussianModel.SteinbergRankThree.Surface.Copies
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

theorem exists_map (S : Surface Ω G P) (j : SitedFieldEmbedding Ω Ω') : ∃ (S' : Surface Ω' G P) (e : S.Ext S'), e.emb = j ∧ (∀ x, e.pt x = x) ∧
    e.frame = (·.map j) ∧ S'.frames = e.frame '' S.frames ∧ S'.generic = S.generic :=
  have ⟨S', e, a, b, c, d⟩ := S.exists_map' j
  ⟨S', e, a, b, c, d, by rw [← e.comap_generic, funext b, comap_id']⟩

namespace Ground
variable {F : S.Ground}

def Connected (F : S.Ground) : Prop := IsConnected F.frames

theorem connected_of_eq (h : F.frames = S.frames) : F.Connected := by rw [Connected, h]; exact S.connected

theorem Connected.mono {F' : S.Ground} (c : F.Connected) (l : F.frames ⊆ F'.frames) : F'.Connected := fun n =>
  (c n).imp fun _ H w p => (H w p).imp fun _ => And.imp_left (l ·)

theorem Independent.exists_flat {z} (h : F.Independent z) : ∃ N, FlatOver F.const N ∧ ∀ n, F.adjoin (z n) ≤ N := by
  let N (n : ℕ) : SubField Ω := n.rec F.const fun n N => N.adjoin (F.kernels (z n))
  have mono : Monotone N := monotone_nat_of_le_succ fun _ => SubField.le_adjoin _ _
  have gen (n r) : (F.enlarge (N n) (mono n.zero_le) r).Generic (z n) := by
    obtain ⟨F', l, g, o⟩ := h n
    have (m) (a : m ≤ n) : N m ≤ F'.const := by
      induction m with
      | zero => exact l.const
      | succ m ih => exact SubField.adjoin_le.2 ⟨ih (Nat.le_of_lt a), fun p => o m a _ (l.frames p.1.2) _⟩
    exact g.anti ⟨this n le_rfl, l.frames⟩
  have this (n) : (N n).Rich ∧ FlatOver F.const (N n) :=
    n.rec ⟨F.rich, .refl _⟩ fun n h => ⟨Var.rich_field ⟨_, _, gen n h.1⟩, h.2.trans (Var.flatOver ⟨_, _, gen n h.1⟩)⟩
  exact ⟨_, .iSup mono (this · |>.2), fun n => le_iSup_of_le (n + 1) (SubField.adjoin_mono (mono n.zero_le))⟩

variable [IsRich Ω] [IsRich Ω'] (F) (j : PartialFieldEmb F.const Ω') (c : F.Connected)
include c

end Ground
end SteinbergRankThree.Surface
