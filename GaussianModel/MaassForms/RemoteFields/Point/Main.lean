import GaussianModel.MaassForms.RemoteFields.Point.SingleElement

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Equiv Set Filter Topology
variable {k K L Ω : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

structure Summand (Y : k.Sub ι) (T : k.Sub κ) where
  s : Mat ι κ
  p : Mat κ ι
  inv {M : Type} [AddCommGroup M] (x : ι → M) : p.app (s.app x) = x
  le : Y ≤ T.comap s
  ge : T ≤ Y.comap p

namespace Summand
variable {Y Y' : k.Sub ι} {T : k.Sub κ} {V : k.Sub μ}

def trans (r : Summand Y T) (t : Summand T V) : Summand Y V :=
  ⟨t.s.comp r.s, r.p.comp t.p, by simp [t.inv, r.inv], fun _ m => by simpa using t.le (r.le m), fun _ m => by simpa using r.ge (t.ge m)⟩

def inl : Summand Y (Y.prod T) := ⟨.inl, .fst, by simp, fun _ m => by simpa, inf_le_left⟩
def inr : Summand T (Y.prod T) := ⟨.inr, .snd, by simp, fun _ m => by simpa, inf_le_right⟩
def reindex (e : ι ≃ κ) : Summand Y (Y.reindex e) := ⟨.pull e.symm, .pull e, by simp, fun _ m => by simpa, le_rfl⟩

theorem exists_family (P : Class k) : ∃ (I : Type) (𝒰 : Ultrafilter I) (n : I → ℕ) (T : ∀ i, k.Sub (Fin (n i))), (∀ i, P (T i)) ∧
    ∀ {ι : Type} [Finite ι] {Y : k.Sub ι}, P Y → ∀ᶠ i in 𝒰, Nonempty (Summand Y (T i)) := by
  let I := Σ n, {T : k.Sub (Fin n) // P T}
  have ex {ι : Type} [Finite ι] {Y : k.Sub ι} (y : P Y) : ∃ i : I, Nonempty (Summand Y i.2.1) := ⟨⟨_, _, P.reindex y⟩, ⟨reindex (Finite.equivFin ι)⟩⟩
  have : Nonempty I := ⟨⟨0, ⊤, P.top⟩⟩
  have : (⨅ i : I, 𝓟 {j : I | Nonempty (Summand i.2.1 j.2.1)}).NeBot := by
    refine iInf_neBot_of_directed' (fun i j => ?_) fun i => principal_neBot_iff.2 (ex i.2.2)
    obtain ⟨l, ⟨r⟩⟩ := ex (P.prod i.2.2 j.2.2)
    exact ⟨l, principal_mono.2 fun _ => .map (inl.trans r).trans, principal_mono.2 fun _ => .map (inr.trans r).trans⟩
  obtain ⟨𝒰, u⟩ := @Ultrafilter.exists_le _ _ this
  refine ⟨I, 𝒰, (·.1), (·.2.1), (·.2.2), fun y => ?_⟩
  obtain ⟨i, ⟨r⟩⟩ := ex y
  exact u (mem_iInf_of_mem i fun _ => Nonempty.map r.trans)

theorem comap_eq (r : Summand Y T) : T.comap r.s = Y := r.le.antisymm' fun x m => r.inv x ▸ r.ge m

variable [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] {R S : Set Site} {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L Ω} {c : SitedFieldEmbedding k Ω} {U : Spectator K R} {A : FlatPair e}
  {W : A.F.Ω.Sub κ} {g : Perm Site} (r : Summand Y T) (D : Degen j U A (c T) W)
include D

theorem both_perm (t : Summand V T) (f : ∀ s ∈ R, g s = s) :
    Both j A.M.j R (c Y) (A.τ (W.comap r.s)) (perm g (c V)) (perm g (A.τ (W.comap t.s))) := by
  simpa only [← Hom.map_comap, comap_eq] using (((D.joint.out g f).comap r.s).symm.comap t.s).symm

theorem both (t : Summand V T) : Both j A.M.j R (c Y) (A.τ (W.comap r.s)) (c V) (A.τ (W.comap t.s)) := by
  simpa only [perm_one] using r.both_perm D t (g := 1) fun _ _ => rfl

theorem rk_eq : rk (W.comap r.s) = rk Y := by
  refine le_antisymm ?_ (by simpa only [Emb.rk_eq] using (r.both D r).below.rk_le)
  have := D.joint.both.below.rk_map_le (by rw [Emb.rk_eq, D.rk_eq]) r.p
  simp only [← Hom.map_map, Emb.rk_eq] at this
  exact (rk_mono fun x m => Lin.Sub.mem_map.2 ⟨_, m, r.inv x⟩).trans (this.trans (rk_mono (map_le_iff.2 r.ge)))

theorem rk_eq' : rk (A.τ (W.comap r.s)) = rk (c Y) := by simp only [Emb.rk_eq, r.rk_eq D]

theorem le_comap (t : Summand V T) {f : Mat ι μ} (l : Y ≤ V.comap f) : W.comap r.s ≤ (W.comap t.s).comap f := by
  simpa only [← Hom.map_comap, Emb.le_iff, l, true_imp_iff] using ((t.both D r).comap f).symm.le (r.rk_eq' D)

theorem eq_perm (t : Summand Y' T) (f : ∀ s ∈ R, g s = s) (h : Y = perm g Y') : W.comap r.s = perm g (W.comap t.s) := by
  refine eq_of_le_of_rk_le ?_ (by rw [Emb.rk_eq, r.rk_eq D, t.rk_eq D, h, Emb.rk_eq])
  simpa only [← SitedFieldEmbedding.map_perm, Emb.le_iff, h.le, true_imp_iff] using (r.both_perm D t f).le (r.rk_eq' D)

theorem «on» (n : S.Countable) (o : On S Y) : On (S ∪ R) (W.comap r.s) := (on_iff (n.union U.countable)).2 fun _ f =>
  (r.eq_perm D r (fun s m => f s (.inr m)) (On.fixed o fun s m => f s (.inl m)).symm).symm

end Summand

variable [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] [Complete k] [Complete K] [Complete L] [IsRich K] [IsRich L] {R : Set Site} {e : SitedFieldEmbedding K L}
  {j : SitedFieldEmbedding L Ω} {c : SitedFieldEmbedding k Ω} {b : SitedFieldEmbedding K k}

end Maass.Remote
