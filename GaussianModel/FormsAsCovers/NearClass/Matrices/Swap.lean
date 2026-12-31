import GaussianModel.FormsAsCovers.NearClass.Matrices.SmallErrors

namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup G] {C : Cells K F G} {T U : Set Site} {η η' : ℝ} {i : C.ι} {m θ c γ : K}
  {s : F} {t u v w d : G}

theorem Swaps.mono (h : C.Swaps i η m θ v w) (l : η ≤ η') : C.Swaps i η' m θ v w :=
  ⟨h.deg.trans (by gcongr), h.acts.congr (fun _ => rfl) (by gcongr), h.symm.trans (by gcongr)⟩

theorem Swaps.smul (h : C.Swaps i η m θ v w) {g : 𝔖} (f : ∀ t ∈ C.S ∪ C.g '' C.S, g t = t) : C.Swaps i η (g • m) (g • θ) v w := by
  have c {α : Type} [MulAction 𝔖 α] (a : α) : g • C.g • a = C.g • g • a := by
    rw [← mul_smul, (Equiv.Perm.Disjoint.commute fun t => (em _).imp (f t) (C.fix t)).eq, mul_smul]
  have a v : g • C.V v = C.V v := (C.lies_V v).fixed fun t m => f t (.inl m)
  have b k : g • C.e k = C.e k := (C.lies_e k).fixed fun t m => f t (.inl m)
  have e (z : K) : g • emb K F z = emb K F (g • z) := (map_smul ..).symm
  refine ⟨?_, (h.acts.smul g).congr fun k => by simp only [pairs, smul_mul', smul_sub, e, c, a, b], ?_⟩
  · have := (Laurent.rank_smul g _).trans_le h.deg
    simpa only [pairs, smul_mul', smul_sub, smul_one, c, a] using this
  · have := (Laurent.rank_smul g _).trans_le h.symm
    simpa only [pairs, smul_mul', smul_sub, c, a] using this

theorem Swaps.value (h : C.Swaps i η m θ v w) (k : C.Swaps i η m θ w v) :
    C.Small (2 * η * ‖C.p i‖) fun k => (C.g • C.e k * emb K F (θ * m) - C.e i * C.g • C.e k) * emb K F (C.pairs v w) := by
  have e (z : K) : C.g • emb K F z = emb K F (C.g • z) := (map_smul ..).symm
  refine ((Small.of_const (C.g • C.e ·) h.symm).add (k.acts.smul C.g)).congr fun k => ?_
  simp only [smul_mul', smul_sub, e, smul_pairs, smul_smul, map_mul, map_sub]; noncomm_ring

variable (C) in
structure Sample (i : C.ι) (η : ℝ) (t : G) (c : K) : Prop where
  lies : Lies C.Sᶜ c
  deg : C.g • C.V t * c = c
  source : c * C.g • C.p i = c
  rank : (1 - η) * ‖C.p i‖ ≤ ‖C.g • C.e i * emb K F c‖

namespace Sample
variable (h : C.Sample i η t c)
include h
omit [AddCommGroup G]

theorem comm (w) : c * C.V w = C.V w * c := (h.lies.apart (C.lies_V w) disjoint_compl_left).commute
theorem pairs (w) : C.pairs t w * c = c * C.V w := by rw [Cells.pairs, mul_assoc, ← h.comm, ← mul_assoc, h.deg]
theorem le : ‖c‖ ≤ ‖C.p i‖ := by rw [← h.source]; exact (rank_mul_le_right ..).trans_eq (Laurent.rank_smul ..)

theorem exists_left : ∃ a : F, Lies C.Sᶜ (a * (C.g • C.e i * emb K F c) - emb K F (C.g • C.p i)) ∧
    ‖a * (C.g • C.e i * emb K F c) - emb K F (C.g • C.p i)‖ ≤ η * ‖C.p i‖ := by
  have o : Lies C.Sᶜ (C.g • C.e i * emb K F c) := on_mul (((C.lies_e i).image _).mono C.disjoint.subset_compl_left) (on_emb h.lies)
  have p : Lies C.Sᶜ (emb K F (C.g • C.p i)) := on_emb (((C.lies_p i).image _).mono C.disjoint.subset_compl_left)
  obtain ⟨a, l, e⟩ := Cells.exists_left C.countable o p (by rw [← map_mul, ← smul_mul', C.idem_p]) (by rw [mul_assoc, ← map_mul, h.source])
  rw [OpHom.rank_map, Laurent.rank_smul] at e
  exact ⟨a, on_sub (on_mul l o) p, by linarith [h.rank]⟩

end Sample

omit [AddCommGroup G] [Consts K F] in
theorem free_spec (i w) : C.g • C.p i * C.V w * (C.g • C.p i * C.V w) = C.g • C.p i * C.V w ∧ ‖C.g • C.p i * C.V w‖ = ‖C.p i‖ * ‖C.V w‖ := by
  have a := C.apart (C.lies_V w) (C.lies_p i)
  rw [a.commute.mul_mul_mul_comm, ← smul_mul', C.idem_p, C.idem_V, a.symm.rank_mul]; simp

variable [PartialOrder G]

namespace Symmetric
variable (h : C.Symmetric)
include h

theorem exists_sample (n : C.V t ≠ 0) (p : 0 < η) :
    ∀ᶠ i in C.thin, ∀ ⦃U : Set Site⦄, U.Countable → Disjoint (C.g '' C.S) U → ∃ c, C.Sample i η t c ∧ Lies Uᶜ c := by
  filter_upwards [h.sample n p] with i ⟨c, l⟩ U u d
  obtain ⟨g, f, o⟩ := exists_fix (C.countable.image C.g) (C.countable.union u) (C.disjoint.symm.union_right d) (C.g • (C.V t * c * C.p i))
  have a := ((C.lies_V t).image C.g).fixed f
  have b := ((C.lies_p i).image C.g).fixed f
  refine ⟨_, ⟨o.mono (by simp), ?_, ?_, ?_⟩, o.mono (by simp)⟩
  · rw [← a]; simp only [← smul_mul', ← mul_assoc, C.idem_V]
  · rw [← b]; simp only [← smul_mul', mul_assoc, C.idem_p]
  · rwa [← ((C.lies_e i).image C.g).fixed f, map_smul, map_smul, ← smul_mul', ← smul_mul', Laurent.rank_smul, Laurent.rank_smul]

theorem injective (k : C.Swaps i η m θ t w) (l : C.Sample i η t c) : ∃ a, ‖a * (m * (c * C.V w)) - C.g • C.p i * C.V w‖ ≤ 4 * η * ‖C.p i‖ := by
  obtain ⟨y, e⟩ := OpField.regular (m * (c * C.V w))
  obtain ⟨a, o, n⟩ := l.exists_left
  obtain ⟨z, ez⟩ : ∃ z, z = y * (m * (c * C.V w)) - 1 := ⟨_, rfl⟩
  have zero : emb K F (m * (c * C.V w) * z) = 0 := by rw [ez, mul_sub, ← mul_assoc _ y, e]; simp
  refine ⟨C.g • C.p i * C.V w * y, ?_⟩
  rw [mul_assoc _ y, ← mul_sub_one, ← ez]
  refine (h.le_of_small (η := 2 * η * ‖C.p i‖) ?_).trans (by linarith)
  have A := Small.of_share (C := C) k.acts.nonneg fun j => (o.apart (C.lies_e j) disjoint_compl_left).rank_mul.trans_le
    (mul_le_mul n (h.rank_le j) (norm_nonneg _) k.acts.nonneg)
  refine (((((k.acts.right c).left fun _ => -a).sub (A.right (C.V w)))).right z).congr fun j => ?_
  have c₁ := (C.apart (C.lies_e j) (on_emb (F := F) (C.lies_p i))).commute
  have c₂ := ((C.lies_e j).apart (on_emb (F := F) l.lies) disjoint_compl_right).commute
  rw [← map_smul] at c₁
  rw [mul_assoc _ (emb K F (C.pairs t w)), ← map_mul, l.pairs]
  simp only [map_mul, mul_assoc] at zero
  simp only [map_mul, mul_assoc, sub_mul, mul_sub, zero, c₁.left_comm, c₂.left_comm]; noncomm_ring

theorem surjective (k : C.Swaps i η m θ t w) (l : C.Sample i η t c) (e : C.g • C.p i * m = m) (n : ‖C.V (t + w)‖ ≤ ‖C.V w‖ + η) :
    ∃ a, ‖m * (c * C.V w) * a - C.g • C.p i * C.V (t + w)‖ ≤ 7 * η * ‖C.p i‖ := by
  obtain ⟨b, inj⟩ := h.injective k l
  have deg := (rank_mul_le_left _ c).trans k.deg
  rw [mul_assoc, l.pairs, mul_assoc] at deg
  replace e : C.g • C.p i * (m * (c * C.V w)) = m * (c * C.V w) := by rw [← mul_assoc, e]
  generalize m * (c * C.V w) = x at *
  obtain ⟨a, r⟩ := exists_right (x := C.V (t + w) * x) (free_spec i (t + w)).1 (by
    rw [mul_assoc, ← mul_assoc (C.V _), C.idem_V, ← (C.apart (C.lies_V _) (C.lies_p i)).commute.left_comm, e])
  refine ⟨a, ?_⟩
  rw [show x * a - C.g • C.p i * C.V (t + w) = (1 - C.V (t + w)) * x * a + (C.V (t + w) * x * a - C.g • C.p i * C.V (t + w)) by noncomm_ring]
  grw [norm_add_le, r, rank_mul_le_left _ a, deg, (free_spec i _).2, n]
  have := norm_sub_norm_le (C.g • C.p i * C.V w) (b * x)
  rw [norm_sub_rev, (free_spec i _).2] at this
  rw [one_sub_mul] at deg
  linarith [rank_mul_le_right b x, norm_sub_norm_le x (C.V (t + w) * x)]

end Symmetric

variable (C) in
def jets (T : Set Site) : Filter (C.ι × K × K) :=
  C.thin.comap Prod.fst ⊓ ⨅ (D : Finset (G × G)) (η : Set.Ioi (0 : ℝ)), 𝓟 {x | C.g • C.p x.1 * x.2.1 = x.2.1 ∧ Lies Tᶜ x.2 ∧
    ∀ q ∈ D, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ C.top → C.Swaps x.1 η x.2.1 x.2.2 q.1 q.2}

theorem tendsto_jets : Tendsto Prod.fst (C.jets T) C.thin := tendsto_inf_left tendsto_comap

theorem eventually_jets : ∀ᶠ x in C.jets T, C.g • C.p x.1 * x.2.1 = x.2.1 ∧ Lies Tᶜ x.2 :=
  mem_inf_of_right (mem_iInf_of_mem ∅ (mem_iInf_of_mem ⟨1, by simp⟩ fun _ h => ⟨h.1, h.2.1⟩))

theorem eventually_swaps (a : 0 ≤ v) (b : 0 ≤ w) (l : v + w ≤ C.top) (p : 0 < η) :
    ∀ᶠ x in C.jets T, C.Swaps x.1 η x.2.1 x.2.2 v w ∧ C.Swaps x.1 η x.2.1 x.2.2 w v := by
  classical
  exact mem_inf_of_right (mem_iInf_of_mem {(v, w), (w, v)} (mem_iInf_of_mem ⟨η, p⟩ fun _ h =>
    ⟨h.2.2 (v, w) (by simp) ⟨a, b, l⟩, h.2.2 (w, v) (by simp) ⟨b, a, add_comm v w ▸ l⟩⟩))

variable [IsOrderedAddMonoid G]

end FormsAsCovers.Near.Cells
