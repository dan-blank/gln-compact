import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {l : Lw S}
theorem mem_up_iff₂ (P : FreeLayerGenusOne l) (W : Subgroup P.P) (d : Y.Q) : d ∈ P.up W ↔ ∃ h : d ∈ P.O, P.q ⟨d, h⟩ ∈ W := ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, m⟩, fun ⟨h, m⟩ => ⟨⟨d, h⟩, m, rfl⟩⟩
theorem relIndex_up (P : FreeLayerGenusOne l) (W : Subgroup P.P) : (P.up W).relIndex l.U.toSubgroup = P.O.toSubgroup.relIndex l.U.toSubgroup * W.index := by
  rw [← Subgroup.relIndex_mul_relIndex (P.up W) P.O.toSubgroup _ (Subgroup.map_subtype_le _) P.fe.2.2.2.2.2.2, mul_comm, ← Subgroup.index_comap_of_surjective W P.fe.2.2.1]
  exact congrArg (_ * Subgroup.index ·) (Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _)
theorem K_le_up (P : FreeLayerGenusOne l) (W : Subgroup P.P) : l.K ≤ P.up W := P.fe.2.2.2.1 ▸ Subgroup.map_mono (W.ker_le_comap P.q)
theorem Oz_mono {Z : L.Su p} {T : L.LocalGaloisTower (Qb p) Z.Q} {v D ζ} {O : Subgroup Z.Q} {e : O →* Multiplicative ℤ_[p]} {N B} {R R' : O → O → Prop} (h : ∀ a b, R a b → R' a b) (o : L.HasLocalZeroOrbit T v D ζ e N B R) : L.HasLocalZeroOrbit T v D ζ e N B R' :=
  let ⟨c, W, s, z, k⟩ := o
  ⟨c, W, s, z, fun i => ⟨(k i).1, fun j => ⟨((k i).2 j).1, fun n => let ⟨σ, a, b, κ, d, f⟩ := ((k i).2 j).2 n; ⟨σ, a, b, κ, d, h _ _ f⟩⟩⟩⟩
theorem exists_addSubgroup_mem_iff_Gl {G G' : Type} [Group G] (K H : Subgroup Y.Q) (h : K ≤ H) (i : G → Y.Q) (π : G → G') : ∃ 𝓖 : AddSubgroup (G' → ℤ_[p]), ∀ F, F ∈ 𝓖 ↔ ∃ E, IsClassKillingSubgroup K H E ∧ ∀ d, i d ∈ H → F (π d) = E (i d) :=
  ⟨⟨⟨⟨{F | ∃ E, IsClassKillingSubgroup K H E ∧ ∀ d, i d ∈ H → F (π d) = E (i d)}, fun ⟨E, a, b⟩ ⟨E', a', b'⟩ => ⟨E + E', ⟨h, ⟨a.2.1.1.add a'.2.1.1, fun x m y o => by
      simp only [Pi.add_apply, a.2.1.2 x m y o, a'.2.1.2 x m y o]; ring⟩, fun d m => by simp [a.2.2 d m, a'.2.2 d m]⟩, fun d m => by simp [b d m, b' d m]⟩⟩,
    0, ⟨h, ⟨continuousOn_const, by simp⟩, by simp⟩, by simp⟩, fun ⟨E, a, b⟩ => ⟨-E, ⟨h, ⟨a.2.1.1.neg, fun x m y o => by simp only [Pi.neg_apply, a.2.1.2 x m y o]; ring⟩, fun d m => by simp [a.2.2 d m]⟩,
      fun d m => by simp [b d m]⟩⟩, fun _ => Iff.rfl⟩
end
end ProPGrothendieck.CurveTowers.T.B
