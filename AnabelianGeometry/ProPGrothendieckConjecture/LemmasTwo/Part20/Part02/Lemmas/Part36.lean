import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
theorem exists_mem_forall_ne_zero_of_add_closed {J R : Type} [Finite J] [CommRing R] [IsDomain R] [CharZero R] {S : Set (J → R)} (ne : S.Nonempty) (ad : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) (h : ∀ j, ∃ v ∈ S, v j ≠ 0) : ∃ v ∈ S, ∀ j, v j ≠ 0 := by
  suffices ∀ F : Set J, F.Finite → ∃ v ∈ S, ∀ j ∈ F, v j ≠ 0 from (this _ Set.finite_univ).imp fun v a => ⟨a.1, fun j => a.2 j trivial⟩
  refine fun F f => f.induction_on _ (ne.imp fun v m => ⟨m, by simp⟩) fun {i F} _ f ⟨u, a, b⟩ => ?_
  obtain ⟨v, c, d⟩ := h i
  have m : ∀ n : ℕ, u + n • v ∈ S := fun n => n.rec (by simpa using a) fun n q => by rw [succ_nsmul, ← add_assoc]; exact ad _ q _ c
  obtain ⟨n, q⟩ := ((eventually_all_finite (f.insert i)).2 fun j o => eventually_cofinite.2 (Set.Subsingleton.finite fun x y z w => by
    simp only [Set.mem_setOf, not_not, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at y w
    refine Nat.cast_injective (mul_right_cancel₀ (fun e : v j = 0 => ?_) (add_left_cancel (y.trans w.symm)))
    exact o.elim (fun t => d (t ▸ e)) fun t => b j t (by simpa [e] using y)) : ∀ᶠ n : ℕ in cofinite, ∀ j ∈ insert i F, (u + n • v) j ≠ 0).exists
  exact ⟨_, m n, q⟩
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem eventually_not_pow_dvd_of_ne_zero₂ {x : ℤ_[p]} (h : x ≠ 0) : ∀ᶠ m in atTop, ¬ (p : ℤ_[p]) ^ m ∣ x := eventually_atTop.2 ⟨x.valuation + 1, fun m l o => by
  have := (PadicInt.mem_span_pow_iff_le_valuation x h m).1 (Ideal.mem_span_singleton.2 o)
  omega⟩
theorem exists_sk_le_of_finite {I : Type} [Finite I] {K : I → Subgroup (padicAbsGaloisGroup p)} (h : ∀ i, Sk (K i)) : ∃ L, Sk L ∧ ∀ i, L ≤ K i := by
  suffices ∀ F : Set I, F.Finite → ∃ L, Sk L ∧ ∀ i ∈ F, L ≤ K i from (this _ Set.finite_univ).imp fun v a => ⟨a.1, fun j => a.2 j trivial⟩
  exact fun F f => f.induction_on _ ⟨⊤, ⟨isClosed_univ, fun B s _ => by rwa [inf_top_eq]⟩, by simp⟩ fun {i F} _ _ ⟨L, a, b⟩ => ⟨L ⊓ K i, ⟨a.1.inter (h i).1, fun B s o => inf_assoc B L (K i) ▸ (h i).2 _ (a.2 B s o) (o.inter a.1)⟩,
    fun j o => o.elim (fun t => t ▸ inf_le_right) fun t => inf_le_left.trans (b j t)⟩
theorem gi_mul₂ {F : ClosedCurveField p} {W : CurveWithCusps F} {g g'} (a : AutomorphismAuxCondition W g) (b : AutomorphismAuxCondition W g') : AutomorphismAuxCondition W (g * g') := ⟨⟨fun s => by rw [← b.1.1 s, ← a.1.1 (g' * s * _)]; simp [mul_assoc], fun V => by rw [mul_smul, a.1.2, b.1.2]⟩, map_mul F.res g g' ▸ mul_mem a.2.1 b.2.1,
  fun m => by rw [map_mul, AlgEquiv.mul_apply, b.2.2.1, a.2.2.1], fun e z => funext fun s => by
    have := (congrFun (b.2.2.2 e z) (g⁻¹ * s * g)).trans (congrFun (a.2.2.2 e z) s)
    simpa [cj, mul_assoc] using this⟩
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] (α : E →* MulAut Q) (P : Set (E × padicAbsGaloisGroup p)) {O : Subgroup Q}
variable (p O) in
def Tq (s : E) : Prop := ∀ y : O, ∃ m : α s y ∈ O, ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l ⟨_, m⟩ = l y
omit [IsTopologicalGroup Q] in
theorem exists_mem_to_iff_tq {s} : (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ↔ Tq p α O s := ⟨fun ⟨c, a, b⟩ y => ⟨b y ▸ (c y).2, fun l o => (congrArg l (Subtype.ext (b y).symm)).trans (a.2 l o y)⟩,
  fun h => ⟨fun y => ⟨_, (h y).1⟩, ⟨⟨_, rfl, fun _ => rfl⟩, fun l o y => (h y).2 l o⟩, fun _ => rfl⟩⟩
variable {ι : Type} {F : ι → ClosedCurveField p} (W : ∀ b, CurveWithCusps (F b)) (h : ∀ b, (F b).Au → Q)
def Tr (s : E) (g : ∀ b, (F b).Au) (q : ι → O) : Prop := Tq p α O s ∧ ∀ b, AutomorphismAuxCondition (W b) (g b) ∧ ActsUpToConjugation α P (W b) (h b) (g b) s (q b)
variable {α P W h} (c : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) {l : O →* Multiplicative ℤ_[p]} (cl : Continuous l)
include c cl
omit [IsTopologicalGroup Q]
theorem exists_transport_mul_padic_hom_add {s s' g g'} {q q' : ι → O} (a : Tr α P W h s g q) (b : Tr α P W h s' g' q') : ∃ r : ι → O, Tr α P W h (s * s') (g * g') r ∧ ∀ i, (l (r i)).toAdd = (l (q i)).toAdd + (l (q' i)).toAdd :=
  ⟨fun i => q i * ⟨_, (a.1 (q' i)).1⟩, ⟨fun y => by
    obtain ⟨m, u⟩ := b.1 y
    obtain ⟨n, v⟩ := a.1 ⟨_, m⟩
    exact ⟨by rwa [map_mul], fun l o => by simpa only [map_mul α, MulAut.mul_apply] using (v l o).trans (u l o)⟩, fun i => ⟨gi_mul₂ (a.2 i).1 (b.2 i).1, (gi_mul₂ (a.2 i).1 (b.2 i).1).1, by simpa using c _ (a.2 i).2.2.1 _ (b.2 i).2.2.1, fun t m => by
      have := (a.2 i).2.2.2 _ (((b.2 i).1.1.1 t).2 m)
      rw [(b.2 i).2.2.2 t m] at this
      simpa [mul_assoc] using this⟩⟩, fun i => by rw [map_mul, (a.1 (q' i)).2 l cl, toAdd_mul]⟩
theorem exists_transport_pow_padic_hom_mul {s g} {q : ι → O} (a : Tr α P W h s g q) (k : ℕ) : ∃ r : ι → O, Tr α P W h (s ^ (k + 1)) (g ^ (k + 1)) r ∧ ∀ i, (l (r i)).toAdd = (k + 1 : ℕ) * (l (q i)).toAdd := by
  induction k with
  | zero => exact ⟨q, by simpa using a, by simp⟩
  | succ k i =>
    obtain ⟨r, u, v⟩ := i
    obtain ⟨t, x, y⟩ := exists_transport_mul_padic_hom_add c cl u a
    exact ⟨t, by rwa [pow_succ, pow_succ g], fun i => by rw [y, v]; push_cast; ring⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
