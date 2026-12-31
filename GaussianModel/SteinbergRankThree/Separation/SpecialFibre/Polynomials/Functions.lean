import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Basic
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.ConstantMaps

namespace SteinbergRankThree.Separation.Jets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable [Datum] {K : Lin} [Tensor K] {𝒥 : Jets K} {M N : K.Map Unit Unit} {B B' : K.Sub Unit} {V V' : Set Addr} {s s' w w' η η' : ℝ}
  {A A' : Addr → K.Sub Unit} {u : Addr} {g : Equiv.Perm Site} {S T : Set Site} {P : Type*}

namespace IsSection

theorem mono (h : 𝒥.IsSection w s V A M) (a : w ≤ w') (b : s' ≤ s) (v : V' ⊆ V) (l : A ≤ A') : 𝒥.IsSection w' s' V' A' M :=
  ⟨h.poly.mono a, fun u => (h.takes u).mono (fun _ m => v m) b le_rfl (l u)⟩
theorem zero : 𝒥.IsSection w s V A 0 := ⟨.zero, fun _ => .zero⟩
theorem add (h : 𝒥.IsSection w s V A M) (k : 𝒥.IsSection w s V A N) : 𝒥.IsSection w s V A (M + N) := ⟨h.poly.add k.poly, fun u => (h.takes u).add (k.takes u)⟩
theorem sum {F : Finset P} {M : P → K.Map Unit Unit} (h : ∀ p ∈ F, 𝒥.IsSection w s V A (M p)) : 𝒥.IsSection w s V A (∑ p ∈ F, M p) :=
  F.sum_induction M _ (fun _ _ => add) zero h
theorem mul (h : 𝒥.IsSection w s V A M) (k : 𝒥.IsPoly w' N) (n : 0 ≤ w := by positivity) : 𝒥.IsSection (w + w') s V A (M * N) :=
  ⟨h.poly.mul k n, fun u => (h.takes u).mul h.poly (k.takes (by simp))⟩
theorem mul_const (h : 𝒥.IsSection w s V A M) (k : (On 𝒥.sitesᶜ).HasMap N) : 𝒥.IsSection w s V A (M * N) :=
  ⟨h.poly.mul_const k, fun u => (h.takes u).mul h.poly ((isPoly_const k).takes (by simp))⟩
theorem const_mul (h : 𝒥.IsSection w s V A M) (k : (On 𝒥.sitesᶜ).HasMap N) (l : ∀ u, ∀ x ∈ A u, N x ∈ A' u) : 𝒥.IsSection w s V A' (N * M) :=
  have p := isPoly_const k
  ⟨by simpa using p.mul h.poly, fun u => (p.takes (l u)).mul p (h.takes u)⟩
end IsSection

namespace Reaches

theorem mono (h : 𝒥.Reaches w s V A u B) (a : w ≤ w') (b : s' ≤ s) (v : V' ⊆ V) (l : A ≤ A') : 𝒥.Reaches w' s' V' A' u B :=
  let ⟨o, M, m, t⟩ := h; ⟨o, M, m.mono a b v l, t.mono (fun _ m => v m) b le_rfl le_rfl⟩
theorem of_le (h : 𝒥.Reaches w s V A u B) (l : B' ≤ B) (o : On 𝒥.sitesᶜ B') : 𝒥.Reaches w s V A u B' :=
  let ⟨_, M, m, t⟩ := h; ⟨o, M, m, t.mono le_rfl le_rfl l le_rfl⟩
theorem bot : 𝒥.Reaches w s V A u ⊥ := ⟨Class.bot _, 0, .zero, Takes.zero.congr (by simp)⟩
variable [Complete K] [IsRich K]

theorem sup (h : 𝒥.Reaches w s V A u B) (k : 𝒥.Reaches w s V A u B') : 𝒥.Reaches w s V A u (B ⊔ B') := by
  obtain ⟨o, M, m, t⟩ := h
  obtain ⟨o', M', m', t'⟩ := k
  obtain ⟨e, a, b⟩ := exists_choice 𝒥.countable (R := B.comap .snd ⊓ B'.comap (.fst - .snd)) (by in_class)
  have k : ∀ x ∈ B ⊔ B', e x ∈ B ∧ x - e x ∈ B' := fun x h => by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 h
    have r (x y) : (B.comap .snd ⊓ B'.comap (.fst - .snd)).Rel x y ↔ y ∈ B ∧ x - y ∈ B' := by simp [Lin.Sub.Rel]
    exact (r ..).1 (b _ y ((r ..).2 ⟨hy, by simpa⟩))
  have a' := Class.HasMap.one.sub a
  refine ⟨Class.sup _ o o', M * e + M' * (1 - e), (m.mul_const a).add (m'.mul_const a'), ?_⟩
  convert (t.mul_const a fun x h => (k x h).1).add (t'.mul_const a' fun x h => (k x h).2) using 1
  noncomm_ring

theorem image (h : 𝒥.Reaches w s V A u B) (k : (On 𝒥.sitesᶜ).HasMap N) (l : ∀ u, ∀ x ∈ A u, N x ∈ A' u) : 𝒥.Reaches w s V A' u (N.image B) := by
  obtain ⟨o, M, m, t⟩ := h
  obtain ⟨e, a, b⟩ := exists_lift 𝒥.countable k o
  have p := isPoly_const k
  refine ⟨k.image o, _, (m.mul_const a).const_mul k l, ((p.takes (X := ⊥) (by simp)).mul p (t.mul_const a fun x h => (b x h).1)).congr fun x h => ?_⟩
  simp [(b x h).2]

theorem cancel {E' E : K.Sub Unit} (h : 𝒥.Reaches w s V A' u B') (l : E' < E) (d : Disjoint (S ∪ 𝒥.sites) T) (j : Disjoint S 𝒥.sites) (c : S.Countable)
    (e' : On T E') (e : On T E) (a : ∀ u, On S (A u)) (b : On S B) (hi : ∀ u, A' u ≤ E' ⊔ A u) (lo : B ⊓ E ≤ B' ⊔ E') : 𝒥.Reaches w s V A u B := by
  have cs := c.union 𝒥.countable
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < exc E E' from (exc_nonneg ..).lt_of_ne' (by simpa using l.not_ge))
  obtain ⟨Q, r, -, q⟩ := (rich_top (Ω := K)).packings.exists_uniform (Fin (n + 1)) cs
  rw [← Q.mix_const (q.off_compl (On.inl b)), Q.mix_unit]
  refine Finset.sup_induction bot (fun _ a _ b => a.sup b) fun i _ => ?_
  obtain ⟨N, o, z, im⟩ := exists_onto cs (On.compl e' d) (On.compl e d) (q i) (by simpa [r] using hn.le)
  have k {X : K.Sub Unit} (x : On S X) {v} : v ∈ X → N v ∈ X := apply_mem_of_indep (On.indep_compl (On.inl x) o).symm
  refine (h.image (N := N) (On.mono o (by simp)) fun u x m => ?_).of_le ?_ (Class.inf _ (On.compl b j.symm) (On.mono (q i) (by simp)))
  · obtain ⟨y, hy, v, hv, rfl⟩ := mem_sup.1 (hi u m)
    simpa [z y hy] using k (a u) hv
  · grw [inf_comm, im, ← image_inf_of_indep (On.indep_compl (On.inl b) o).symm (On.indep (On.inl b) e d).symm, inf_comm, lo, N.image_sup]
    exact sup_le le_rfl (Lin.Map.image_le_iff.2 fun x m => by simp only [Lin.Map.mem_preimage, z x m, zero_mem])

end Reaches

end SteinbergRankThree.Separation.Jets
