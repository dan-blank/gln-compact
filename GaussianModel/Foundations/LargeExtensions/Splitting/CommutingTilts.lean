import GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import GaussianModel.Foundations.LargeExtensions.Roots.DirectImage
import GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Roots MeasureTheory Topology
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {ι G : Type} [Finite ι] [MeasurableSpace G] {u : Label Ω G} {j : SitedFieldEmbedding L Ω}
  {T : Set Site} {V : Set G} {ε r : ℝ}

def cut {c : Label L G} (n : c.In Neutral) (v : MeasurableSet V) : Cut L := ⟨c V, c Vᶜ, c.isCompl v, n _, n _⟩

theorem inv_iff_splits {c : Label L G} (n : c.In Neutral) {X : L.Sub ι} : c.Inv X ↔ ∀ V (v : MeasurableSet V), (cut n v).Splits X := Label.inv_iff

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

omit [Complete Ω] in
theorem rk_event_pos (n : ∀ g {V}, MeasurableSet V → rk (u ((· * g⁻¹) ⁻¹' V)) = rk (u V)) (v : MeasurableSet V) (m : V ∈ 𝓝 1) : 0 < rk (u V) := by
  refine lt_of_lt_of_le ((rk_nonneg _).lt_of_ne' fun e => ?_) (rk_mono (u.mono v interior_subset))
  have t := (u.isCompl (measurableSet_interior (s := V))).sup_eq_top
  rw [rk_eq_zero.1 e, bot_sup_eq] at t
  simpa using congrArg rk (eq_bot_of_translates (u := u) (R := ⊤) isOpen_interior (mem_interior_iff_mem_nhds.2 m) fun g =>
    (eq_of_le_of_rk_le le_top (by rw [n g measurableSet_interior.compl, t])).ge)

variable [SecondCountableTopology G]

theorem inv_iff_of_isMul {c v : Label Ω G} (m : Label.IsMul c v u) {X : Ω.Sub ι} (i : v.Inv X) : c.Inv X ↔ u.Inv X := by
  obtain ⟨k, rfl⟩ := Label.isMul_iff.1 m
  exact ⟨(Label.inv_mul · i), fun h => k.mul_inv_cancel_right ▸ Label.inv_mul h (v.inv_le_map i)⟩

def HasCocycle (j : SitedFieldEmbedding L Ω) (u : Label Ω G) : Prop :=
  ∀ A : Set Site, A.Countable → ∃ (c : Label L G) (v : Label Ω G), c.In Neutral ∧ v.In (On Aᶜ) ∧ Label.IsMul (c.image j.toEmb) v u

namespace HasCocycle
variable (h : HasCocycle j u) {t : Tilt (L.Sub ι)} {X Y : L.Sub ι}
include h

theorem inv (k : t.All fun Z => u.Inv (j Z)) (H : ∀ c : Cut L, t.All c.Splits → c.Splits X) : u.Inv (j X) := by
  obtain ⟨A, a, x, o⟩ := Site.exists_large ((eventually_on X).and (t.all eventually_on).eventually)
  obtain ⟨c, v, n, off, m⟩ := h A a
  have e {Z : L.Sub ι} (z : On A Z) : u.Inv (j Z) ↔ ∀ V (v : MeasurableSet V), (cut n v).Splits Z := by
    rw [← inv_iff_of_isMul m (Label.inv_of_indep fun V => ⟨A, j.on z, off V⟩), Label.inv_image, inv_iff_splits n]
  exact (e x).2 fun V v => H _ ((o.and k).imp fun Z z => (e z.1).1 z.2 V v)

end HasCocycle
end GaussianFoundations.Splitting
