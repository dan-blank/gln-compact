import GaussianModel.FormsAsCovers.RankModules.WildModules.GradingRelation
import GaussianModel.FormsAsCovers.RankModules.WildModules.ChainPullback
import GaussianModel.FormsAsCovers.RankModules.WildModules.Regularity

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open FormsAsCovers.Tuples.Stable (box mem_box exc_img_eq_exc_pre exc_img_img_le)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k N} {R : Set Site}
  {b t : N.Sub Unit → N.Sub Unit → ℝ} {n : ℕ} {a d : Op k} {γ η η' α : ℝ} {g : Laurent.Sym}

theorem Kron.IsPiece.moved {X Z Z' : N.Sub Unit} (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) :
    M.IsPiece X Z Z' → M.IsPiece (perm g X) (perm g Z) (perm g Z') := fun ⟨l, S, s, x, z, z'⟩ =>
  ⟨by simpa, g '' S, Site.image_of_fix f ▸ Set.image_mono s, On.image x g, g.image_compl S ▸ On.image z g, g.image_compl S ▸ On.image z' g⟩

theorem Kron.HasStableTests.moved (h : M.HasStableTests j d t γ η α) (l : Lies (M.sites ∪ M.spare) d) (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) :
    M.HasStableTests j d (fun A B => t (perm g A) (perm g B)) γ η α := by
  have e {a : Op k} (l : Lies (M.sites ∪ M.spare) a) : (a.map j.toHom).map (perm g).toHom = a.map j.toHom := (smul_map j g a).trans (by rw [l.fixed f])
  have r := e l ▸ irregularity_map (perm g) (d.map j.toHom)
  refine ⟨fun w p => by simpa using h.bound (w.moved f) (p.moved f), fun x y z u v => h.add (x.moved f) (y.moved f) (z.moved f) (by simpa) (by simpa),
    fun p m m' w w' s s' i i' rel => ?_⟩
  exact h.robust p (fun _ _ l => (perm g).mono (m l)) (fun _ _ l => (perm g).mono (m' l)) (w · |>.moved f) (w' · |>.moved f) (by simpa using s) (by simpa using s')
    (by simpa only [r]) (by simpa only [r]) (by simpa only [e (M.letter_lies _)] using rel.map (perm g))

namespace Degeneration
variable (Δ : Degeneration j R b)

theorem graph_lim (a : Op k) : ((up Δ.emb a).map Δ.e.toHom).graph = Δ.Λ.lim fun i => (a.map (Δ.ground i).toHom).graph := by simp [Δ.e_emb]

variable (M n) in
structure Side where
  P : N.Sub Unit
  wild : M.IsWild j P
  far : On Δ.sitesᶜ P
  D : ℕ → N.Sub Unit
  mono : Monotone D
  zero : D 0 = ⊥
  last : D n = ⊤
  wild_step (l) : M.IsWild j (D l)
  far_step (l) : On Δ.sitesᶜ (D l)
  Z : Δ.L.Sub Unit
  V (i) : (Δ.Q i).lin.Sub Unit
  value (i) : On (M.sites ∪ M.spare)ᶜ ((Δ.Q i).raise (V i))
  lim : Δ.Λ.lim V = Δ.e Z

namespace Side
variable {Δ} (s : Δ.Side M n)

def step (l : ℕ) : Δ.L.Sub Unit := Δ.φ s.P ⊓ s.Z ⊓ Δ.φ (s.D l)

def term (i) (l : ℕ) : (Δ.Q i).lin.Sub Unit := (Δ.Q i).lax s.P ⊓ s.V i ⊓ (Δ.Q i).lax (s.D l)

theorem e_step (l) : Δ.e (s.step l) = Δ.Λ.lim (s.term · l) := by simp [step, term, Δ.e_φ s.far, Δ.e_φ (s.far_step l), s.lim]

theorem term_mono (i) : Monotone (s.term i) := fun _ _ l => inf_le_inf_left _ (Lax.mono _ (s.mono l))

theorem term_le (i l) : s.term i l ≤ (Δ.Q i).lax s.P := inf_le_left.trans inf_le_left

theorem pull_eq (i l) : s.P ⊓ (Δ.Q i).raise (s.term i l) = s.P ⊓ (Δ.Q i).raise (s.V i ⊓ (Δ.Q i).lax (s.D l)) :=
  eq_of_le_of_rk_le (inf_le_inf_left _ ((Δ.Q i).raise_le_iff.2 (inf_le_inf_right _ inf_le_right))) (by
    simp only [Piece.rk_pull, term, inf_assoc, inf_left_idem, le_refl])

end Side

variable (acts : Acts j) (sub : M.sites ∪ M.spare ⊆ R)
include acts sub

theorem induces (l : Lies (M.sites ∪ M.spare) a) (i) : Piece.Induces (Δ.Q i) (a.map j.toHom) (a.map (Δ.ground i).toHom) :=
  have l := l.mono (sub.trans Δ.disjoint.subset_compl_right)
  ⟨acts.keeps (Δ.on_top i) l, by simpa using Δ.ground_eq i (Op.lies_iff.1 l)⟩

theorem tendsto_growth {P V Z} (w : M.IsWild j P) (o : On Δ.sitesᶜ P) (lim : Δ.Λ.lim V = Δ.e Z) :
    Tendsto (fun i => (M.growth j (P ⊓ (Δ.Q i).raise (V i)) - M.growth j (P ⊓ (Δ.Q i).bot)) / (Δ.Q i).size) Δ.𝒰 (𝓝 (M.tilt Δ.emb (Δ.φ P ⊓ Z))) := by
  have t (a : Op k) : Tendsto (fun i => rk (img (a.map (Δ.ground i).toHom) ((Δ.Q i).lax P ⊓ V i))) Δ.𝒰 (𝓝 (rk (img (up Δ.emb a) (Δ.φ P ⊓ Z)))) := by
    convert Δ.Λ.tendsto_rk _ using 2
    rw [← img_ultra Δ.Λ (Δ.graph_lim a), ← Δ.e.rk_eq, ← img_map]; simp [lim, Δ.e_φ o]
  have e {a} (m : a ∈ own M.toMod) i (idem : a * a = a) :=
    have l : Lies (M.sites ∪ M.spare) a := Lies.mono m.2 Set.subset_union_left
    (Δ.induces acts sub l i).rk_img (w.keeps m.1 l) (acts.keeps (Δ.on_bot i) (l.mono (sub.trans Δ.disjoint.subset_compl_right)))
      (IsIdempotentElem.map idem (Op.mapHom j.toHom))
  refine ((t M.q).sub ((t M.p).const_mul M.l)).congr fun i => ?_
  rw [eq_div_iff (Δ.Q i).size_pos.ne', Kron.growth, Kron.growth, e M.p_mem i M.p_idem, e M.q_mem i M.q_idem]; ring

variable {Δ}

end Degeneration
end FormsAsCovers.Labels
