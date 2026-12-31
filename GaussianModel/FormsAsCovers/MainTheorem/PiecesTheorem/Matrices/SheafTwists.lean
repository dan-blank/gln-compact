import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericRanks
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SolutionSpans
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.InnerMatrices
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.BlockTuple

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
open Free (act act_act)

section
variable {K α β : Type} [OpField K] [Fintype α] [Fintype β] {m m' : α → Type} {n n' : β → Type} [∀ a, Fintype (m a)] [∀ a, Fintype (m' a)] [∀ b, Fintype (n b)] [∀ b, Fintype (n' b)]

variable (K α) in
def curry {ρ : Type} (M : ρ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module Kᵐᵒᵖ (M i)] : (∀ p : α × ρ, M p.2) ≃ₗ[Kᵐᵒᵖ] α → ∀ i, M i :=
  ⟨⟨⟨fun x b i => x (b, i), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x p => x p.1 p.2, fun _ => rfl, fun _ => rfl⟩

theorem len_congr {M N M' N' : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] [AddCommGroup M'] [Module Kᵐᵒᵖ M'] [AddCommGroup N'] [Module Kᵐᵒᵖ N']
    {f : M →ₗ[Kᵐᵒᵖ] N} {g : M' →ₗ[Kᵐᵒᵖ] N'} (a : M ≃ₗ[Kᵐᵒᵖ] M') (b : N ≃ₗ[Kᵐᵒᵖ] N') (e : ∀ x, g (a x) = b (f x)) : len f = len g := by
  rw [len, len, ← a.range_comp g, show g ∘ₗ a.toLinearMap = b.toLinearMap ∘ₗ f from LinearMap.ext e, LinearMap.range_comp, ← Submodule.map_bot b.toLinearMap, Rk.map_eq b.injective]

end

variable {F Ω P ρ α β : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {o : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] {deg : ρ → Deg H} {φ : F →ₒ Ω}

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

namespace NearSectionPair
variable (T L o)

variable (deg) in
abbrev Twist (n : ℝ) := ∀ i, L.mod.obj (deg i + o + T.deg (n, n))

theorem isFree_block (s : Prime.blocks Y deg) (i j) : T.IsFree (deg j + o) (deg i + o) (QuaternionForms.move T.free (s.1 i j)) :=
  ⟨let ⟨g, e⟩ := exists_move_eq T.free (s.1 i j); fun q => by rw [add_sub_add_right_eq_sub, e]; exact Y.hasSwaps.copy g (s.2 i j q),
    (lies_move _ (Nominal.lies _)).mono (Set.image_univ.trans_le T.off_free.subset_compl_right)⟩

def sect (s : Prime.blocks Y deg) (n : ℝ) : T.Twist o L deg n →ₗ[Y.flat.Cᵐᵒᵖ] T.Twist o L deg n := .pi fun i => ∑ j, ((T.isFree_block o s i j).maps M).lim L (n, n) ∘ₗ .proj j

variable (deg) in
def raise (z : Y.flat.Fn) (m n : ℝ) : T.Twist o L deg m →ₗ[Y.flat.Cᵐᵒᵖ] T.Twist o L deg n := .piMap fun _ => act L _ _ z

variable {T L o}

variable (T L) in
def Doubles (a : ρ → Deg H) : Prop := ∀ n : ℕ, 0 < n → ∃ x : Fin 2 × Fin 2 → Subring.center Y.Ring, (∀ j, (x j).1 ∈ Y.all.sec (T.deg (n, n))) ∧
  ∀ i, ⨆ j, (act L (a i + T.deg (n, n)) (a i + T.deg (↑(2 * n), ↑(2 * n))) (Y.steady (x j))).range = ⊤

end NearSectionPair

namespace Sites
variable (N : Sites T A) (W : Standard S φ T.reserved) (D : ℕ)

variable (deg) in
structure Entry where
  s : Prime.blocks Y deg
  p : Op A.L
  (u z : Up F)
  lies : Lies B.rowsᶜ p
  eq : A.ι p = N.Φ u
  jets : W.Jets D (up φ u) z

def entry (s : Prime.blocks Y deg) : N.Entry deg W D := ⟨s, 1, 1, 1, .of_fixed smul_one, by simp, by
  rw [map_one]; exact ⟨W.one_mem D.cast_nonneg, .of_fixed smul_one, Pads.IsPoly.one.mono ⟨D.cast_nonneg, D.cast_nonneg⟩,
    fun l x => (W.act_one (sub_nonneg.2 l) (sub_le_self _ D.cast_nonneg) x).trans (one_smul ..).symm⟩⟩

instance : Zero (N.Entry deg W D) := ⟨N.entry W D 0⟩

variable {N W D}

variable (o L) in
def Entry.act (n : ℕ) (e : N.Entry deg W D) := T.sect o L e.s (n + D) ∘ₗ T.raise o L deg (up T.ι e.z) n (n + D)

variable [Serves Y.C F] {k : Deg H → ℕ} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg)

def Entry.val (e : N.Entry deg W D) : Op A.L := G.fold e.s * e.p

include G in
theorem tendsto_size : Tendsto (fun n : ℕ => mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (T.Twist o L deg n)) / n ^ 2) atTop (𝓝 1) := by
  convert tendsto_finsetSum .univ fun i _ => (R _ (G.isConvex i)).generates.tendsto_dim (R _ (G.isConvex i)).1.1 using 2 with n
  · rw [mass, ← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, Rk.pi, ENNReal.toReal_sum fun _ _ => Rk_finite _ _, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => congrArg (· / _) (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  simp only [← rk_one R]
  rw [← rk_blocks, show blockDiagonal' _ = G.V * G.U from G.VU ▸ Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
    obtain rfl | n := eq_or_ne i j
    exacts [by simp [Inner.block], by simp [Inner.block, n, blockDiagonal'_apply_ne, (inner R).act_zero (G.isConvex j) (G.isConvex i)]]]
  refine le_antisymm (le_trans ?_ ((Mx.rk_mul_le_left _ G.V).trans (Mx.rk_mul_le_right G.U _))) ((Mx.rk_mul_le_right ..).trans ((Mx.rk_le_rows _).trans (by simp)))
  rw [← Matrix.mul_assoc, G.UV, Matrix.one_mul, G.UV, Mx.rk_one]; simp

end FormsAsCovers.Summit.Prime.Yoneda.Sites
