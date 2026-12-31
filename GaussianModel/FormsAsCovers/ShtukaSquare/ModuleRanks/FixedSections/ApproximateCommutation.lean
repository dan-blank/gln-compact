import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.RowPresentation
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.FinitePointDetermination

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open scoped ENNReal NNReal
variable {R Λ ι κ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {δ δ' : ℝ≥0∞}

section
variable {V : Type} [AddCommGroup V] [Module Λ V] [Fintype ι] [Fintype κ]

def rowOf (f : ι → Module.End Λ V) : (ι → V) →ₗ[Λ] V := ∑ i, f i ∘ₗ .proj i

@[simp] theorem rowOf_apply (f : ι → Module.End Λ V) (ξ) : rowOf f ξ = ∑ i, f i (ξ i) := LinearMap.sum_apply ..

theorem rowOf_mem {f : ι → Module.End Λ V} {A B : Submodule Λ V} {ξ} (h : ∀ i, A ≤ B.comap (f i)) (m : ξ ∈ pi .univ fun _ : ι => A) : rowOf f ξ ∈ B :=
  rowOf_apply f ξ ▸ sum_mem fun i _ => h i (m i trivial)

theorem knot_le {X Rel L B A : Submodule Λ V} {z : Module.End Λ V} {α β : ι → Module.End Λ V} {E : κ → ι → Module.End Λ V} (sub : A ≤ Rel ⊓ X) (br : B ≤ Rel) (bl : B ≤ L)
    (hz : B ≤ B.comap z) (hα : ∀ i, Rel ⊓ X ≤ (Rel ⊓ X).comap (α i) ∧ L ≤ L.comap (α i)) (hβ : ∀ i, Rel ⊓ X ≤ Rel.comap (β i))
    (hE : ∀ k i, X ≤ X.comap (E k i) ∧ L ≤ L.comap (E k i) ∧ G ((Rel ⊓ X).map (E k i)) Rel ≤ δ) (total : G X (Rel ⊓ X ⊔ L) ≤ δ) (single : G (Rel ⊓ X ⊓ L) B ≤ δ) :
    let Ker := (pi .univ fun _ => X) ⊓ (pi .univ fun _ => B).comap (.pi fun k => rowOf (E k))
    G (A.map z) Rel ≤ G A (Ker.map (rowOf α) ⊔ B) + G (Ker.map (z ∘ₗ rowOf α - rowOf β)) B + ((Fintype.card ι + 1) * (Fintype.card κ + 1) : ℕ) * δ := by
  intro Ker
  let Z := (pi .univ fun _ => Rel ⊓ X) ⊓ (pi .univ fun _ => B).comap (.pi fun k => rowOf (E k))
  have le : (pi .univ fun _ : ι => Rel ⊓ X) ≤ pi .univ fun _ => X := pi_mono fun _ _ => inf_le_right
  have key : G Ker (Z ⊔ pi .univ fun _ => L) ≤ ∑ _ : ι, δ + (∑ _ : κ, ∑ _ : ι, δ + ∑ _ : κ, δ) := by
    refine (G.mono_left (inf_le_inf_left _ (comap_mono (pi_mono fun _ _ => bl)))).trans ((kernel_le G (.pi fun k => rowOf (E k)) (L := pi .univ fun _ => L) (L' := pi .univ fun _ => L)
      (X' := pi .univ fun _ => X) (A' := pi .univ fun _ => Rel) le
      (fun _ m k _ => rowOf_mem (hE k · |>.1) m) fun _ m k _ => rowOf_mem (hE k · |>.2.1) m).trans (add_le_add ?_ (add_le_add ?_ ?_)))
    · refine (G.anti_right fun ξ m => ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun _ _ => total))
      choose a i b j e using fun i => mem_sup.1 (m i trivial)
      exact mem_sup.2 ⟨a, fun _ _ => i _, b, fun _ _ => j _, funext e⟩
    · refine (G.mono_left ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun k _ => (G.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => (hE k i).2.2)))
      exact map_le_iff_le_comap.2 fun _ m k _ => rowOf_mem (fun i => map_le_iff_le_comap.1 (le_iSup (fun i => (Rel ⊓ X).map (E k i)) i)) m
    refine (G.mono_left fun ξ m => ?_).trans ((G.pi ..).trans_le (Finset.sum_le_sum fun _ _ => single))
    exact fun k u => ⟨⟨m.1.1 k u, m.1.2 k u⟩, m.2 k u⟩
  have a : G A (Z.map (rowOf α) ⊔ L) ≤ G A (Ker.map (rowOf α) ⊔ B) + G Ker (Z ⊔ pi .univ fun _ => L) :=
    (G.triangle ..).trans (add_le_add le_rfl ((le_of_sup G (sup_le_sup_left (le_sup_of_le_right bl) _)).trans ((G.anti_right
      ((Submodule.map_sup ..).trans_le (sup_le_sup_left (map_le_iff_le_comap.2 fun _ => rowOf_mem (hα · |>.2)) _))).trans (G.map_le ..))))
  have b : G (A ⊓ (Z.map (rowOf α) ⊔ L)) (Z.map (rowOf α) ⊔ B) ≤ δ := (le_of_sup G fun ξ m => by
    obtain ⟨_, ⟨u, i, rfl⟩, v, j, rfl⟩ := mem_sup.1 m.2
    exact add_mem (mem_sup_right (mem_sup_left ⟨u, i, rfl⟩))
      (mem_sup_left ⟨(Submodule.add_mem_iff_right _ (rowOf_mem (hα · |>.1) i.1)).1 (sub m.1), j⟩)).trans ((G.anti_right le_sup_right).trans single)
  have c : G (Z.map (rowOf α) ⊔ B) (Rel.comap z) ≤ G (Ker.map (z ∘ₗ rowOf α - rowOf β)) B := by
    refine (le_of_sup G (sup_le_sup_left (hz.trans (comap_mono br)) _)).trans ?_
    rw [G.map_left, G.map_left]
    exact le_of_inf G (inf_le_inf_right _ le) fun ξ m k => (Rel.sub_mem_iff_left (rowOf_mem hβ m.1)).1 (br k)
  grw [G.map_left, G.triangle _ (Z.map (rowOf α) ⊔ B), through G A (Z.map (rowOf α) ⊔ L), a, b, c, key]
  exact le_of_eq (by simp; ring)

end

variable {U : SubquotientModule₂ ℚ R Λ} {𝓡 : Graded ℚ R} {L Rel : ℚ → Submodule Λ U.V} {a b c T : ℚ} {s s' : R}

end FormsAsCovers.Blur.ModuleRanks.Fixed
