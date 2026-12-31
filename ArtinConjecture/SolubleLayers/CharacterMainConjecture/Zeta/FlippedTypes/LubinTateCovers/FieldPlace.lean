import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedClosure
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
open Filter Topology Function Z.K NumberField Set
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {σ : k →+* ℂ} {w : Z.K.Pl k}
  {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {X : CMTypeData k p} {f : ℕ} (T : FlipDat X B f)

def pl (u : Bool) : Z.K.Pl k := (existsUnique_induces X.ι (T.τ u 0)).exists.choose

theorem induces (u r) : Induces X.ι (T.τ u r) (pl T u) := by
  induction r with
  | zero => exact (existsUnique_induces X.ι (T.τ u 0)).exists.choose_spec
  | succ r ih => intro x; rw [← T.norm_c, T.succ, B.norm_ς, T.norm_c, ih x]

theorem τ_mem (u r) : T.τ u r ∈ X.Φ ↔ u = true := by cases u <;> simp [T.conj, X.type, T.mem]

theorem pl_mem_conn_iff (u) : pl T u ∈ X.conn ↔ u = true :=
  ⟨fun h => by_contra fun n => T.ordinary.subset ⟨h, _, mt (τ_mem T u 0).1 n, induces T u 0⟩, fun h => ⟨_, (τ_mem T u 0).2 h, induces T u 0⟩⟩

theorem mem_cm (cs r) : σ ∈ (T.cm cs r).Φ ↔ (σ ∈ X.Φ ↔ ∀ u, σ ≠ T.τ u r) := by
  have : ComplexEmbedding.conjugate σ = T.τ true r ↔ σ = T.τ false r := by rw [T.conj]; exact star_involutive.eq_iff
  simp [FlipDat.cm, CMTypeData.flip, this, and_comm]

theorem mixed_eq (hf : 2 ≤ f) (cs r) : (T.cm cs r).mixed = range (pl T) := by
  refine Subset.antisymm (fun w ⟨⟨a, ha, ia⟩, b, hb, ib⟩ => by_contra fun n => ?_) (range_subset_iff.2 fun u => ?_)
  · have : ∀ σ, Induces X.ι σ w → (σ ∈ (T.cm cs r).Φ ↔ σ ∈ X.Φ) := fun σ h => (mem_cm T cs r).trans
      (iff_true_right fun u e => n ⟨u, (existsUnique_induces X.ι σ).unique (e ▸ induces T u r) h⟩)
    exact T.ordinary.subset ⟨⟨a, (this a ia).1 ha, ia⟩, b, mt (this b ib).2 hb, ib⟩
  have a : T.τ u r ∈ (T.cm cs r).Φ ↔ u = false := by rw [mem_cm, τ_mem]; cases u <;> simp
  have b : T.τ u (r + 1) ∈ (T.cm cs r).Φ ↔ u = true := by
    rw [mem_cm, τ_mem]
    refine iff_true_right fun v e => ?_
    obtain rfl : u = v := Bool.eq_iff_iff.2 (by rw [← τ_mem T u (r + 1), e, τ_mem])
    have : f = 1 := by simpa using (τ_eq_iff T _ _ _).1 e
    omega
  cases u
  · exact ⟨⟨_, a.2 rfl, induces T _ _⟩, _, mt b.1 (by simp), induces T _ _⟩
  · exact ⟨⟨_, b.2 rfl, induces T _ _⟩, _, mt a.1 (by simp), induces T _ _⟩

variable {T} (U : Cyc K f T)

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
