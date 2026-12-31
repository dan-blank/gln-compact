import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Finset
open ProPGrothendieck.SO.U (IsUniversalNormHom)
variable {p : ℕ} {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] {ρ : Representation ℤ G M}
theorem isCoboundaryOn_unique_of_dense [IsTopologicalGroup G] {s : Set G} (d : Dense (Subgroup.closure s : Set G)) {c} {u v : G → M} (h : IsCoboundaryOn ⊤ ρ c u) (k : IsCoboundaryOn ⊤ ρ c v) (e : ∀ x ∈ s, u x = v x) : u = v := by
  obtain ⟨lu, cu⟩ := isCoboundaryOn_top_iff.1 h
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 k
  have m : ∀ g h, u (g * h) - v (g * h) = u g - v g + ρ g (u h - v h) := fun g h => by rw [map_sub]; linear_combination (norm := abel) cu g h - cv g h
  have o : u 1 - v 1 = 0 := by simpa using m 1 1
  refine funext fun g => sub_eq_zero.1 (d.induction (P := fun g => u g - v g = 0) (fun g q => ?_) ((lu.sub lv).isClosed_fiber 0) g)
  induction q using closure_induction with
  | mem x q => exact sub_eq_zero.2 (e x q)
  | one => exact o
  | mul a b _ _ q r => rw [m, q, r, map_zero, add_zero]
  | inv a _ q => simpa [o, q] using (m a⁻¹ a).symm
end ProPGrothendieck.SO.V
