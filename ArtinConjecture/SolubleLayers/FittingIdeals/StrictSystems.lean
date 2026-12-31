import ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Exactness

namespace ArtinSoluble.R
open T2 Function Probing TensorProduct
variable {A G : Type} [CommRing A] [Group G]

namespace T2
variable {T N N' : T2 A} {f : T.Hom N} {g : N.Hom N'}

theorem Hom.IsQuasiIso.comp (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso where
  inj c h h' := hf.inj c h (hg.inj _ (by simp [← f.comm, h]) h')
  mid z c h := by
    obtain ⟨c, h1, rfl⟩ := hg.mid _ _ h
    obtain ⟨c, h2, rfl⟩ := hf.mid _ _ h1.symm
    exact ⟨c, h2, rfl⟩
  surj z := by
    obtain ⟨y, c, h⟩ := hg.surj z
    obtain ⟨x, c', h'⟩ := hf.surj y
    exact ⟨x, c + g.c c', by simp [h', h, g.comm, add_assoc]⟩

theorem Hom.IsQuasiIso.lift [Module.Projective A T.Z] (hg : g.IsQuasiIso) (hs : Surjective g.z) {k : T.Hom N'} (hk : k.IsQuasiIso) :
    ∃ f : T.Hom N, f.IsQuasiIso := by
  obtain ⟨z, hz⟩ := projMod (0 : A) T.Z _ _ g.z k.z (by simp) fun _ => hs _
  have inj : Injective (N.d.prod g.c) :=
    (injective_iff_map_eq_zero _).2 fun c h => hg.inj c (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨c, hc⟩ := exists_factor inj ((z ∘ₗ T.d).prod k.c) fun x => by
    simpa using hg.mid (z (T.d x)) (k.c x) (by rw [hz, k.comm])
  simp at hc
  refine ⟨⟨c, z, fun x => (hc x).1.symm⟩, fun x h (h' : c x = 0) => hk.inj x h (by rw [← (hc x).2, h', map_zero]),
    fun x y (h : z x = _) => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl, e⟩ := hk.mid x (g.c y) (by rw [← hz, h, g.comm])
    exact ⟨x, rfl, inj (by simp [hc, h, e])⟩
  · obtain ⟨x, y, h⟩ := hk.surj (g.z w)
    obtain ⟨y, e, -⟩ := hg.mid (z x - w) y (by simp [hz, h])
    exact ⟨x, y, by simp [e]⟩

end T2

variable {p : ℕ} [Fact p.Prime] {F : Frame G} [IsDirectedOrder F.ι] {P : Probing F.ι} {N N' : Two A G P.Stage}
  [IsAddTorsionFree A]

namespace Two.Raw
variable (hN : N.Raw p) (i : Bool) (E : Type) [AddCommGroup E] [Module A E]
include hN

theorem good (hF : F.Ok p) {𝔫 : Ideal A} (hp : (p : A) ∈ 𝔫)
    (hs : ∀ {a : P.Stage}, F.Bot a.L a.L → (N.obj a).free.Spans 𝔫) : N.strict.bar.Good F 𝔫 := by
  have t1 L := (hN.tf L).1
  have t2 L := (hN.tf L).2
  have n2 := Sys.Nice.fr hF (N := N.strict) (Φ := Fn.Z A) (hN.nice hF).2
  have n1 := (n2.prod hF (Ψ := Fn.C A) (hN.nice hF).1).fr hF
  refine ⟨(n1.nice_sys_bar_degree_zero hF).good hF (fun L => ?_) hp, n1.good hF (fun _ => Fr.flat) hp, n2.good hF (fun _ => Fr.flat) hp,
    fun {B} b => ?_⟩
  · obtain ⟨R, h, _, _⟩ := hN.perf (st (default : P.Good L))
    exact ((hN.quasiIso_toStrict L).flat_iff (free _) (Bar.res _)).1 ((((hN.isQis L).π default).flat_iff (free _) R).2 h)
  · exact ((hN.quasiIso_toStrict B).spans_iff (free _) (Bar.res _) 𝔫).1
      ((((hN.isQis B).π default).spans_iff (free _) (free _) 𝔫).2 (hs b))

noncomputable def ofHo (L) : (tor A i E).obj (N.diag L).ho ≃ₗ[A] (Bar.res (N.strict.obj L)).H i E :=
  .ofBijective (Res.cmp i E _ ∘ₗ (tor A i E).map (N.toStrict L)) <| by
    have t1 L := (hN.tf L).1; have t2 L := (hN.tf L).2
    exact (Res.cmp_bijective _ i E).comp ((hN.quasiIso_toStrict L).tor i E)

noncomputable def toStage {L} (Q : P.Good L) : (Bar.res (N.strict.obj L)).H i E ≃ₗ[A] (tor A i E).obj (N.obj (st Q)) :=
  (hN.ofHo i E L).symm ≪≫ₗ .ofBijective _ (((hN.isQis L).π Q).tor i E)

theorem toStage_cmp {L} (Q : P.Good L) (x) :
    hN.toStage i E Q (Res.cmp i E _ ((tor A i E).map (N.toStrict L) x)) = (tor A i E).map ((N.diag L).π Q) x :=
  congrArg ((tor A i E).map _) ((hN.ofHo i E L).symm_apply_apply x)

theorem exists_ho {L} (x : (Bar.res (N.strict.obj L)).H i E) :
    ∃ y, Res.cmp i E _ ((tor A i E).map (N.toStrict L) y) = x := (hN.ofHo i E L).surjective x

theorem toStage_map (hN' : N'.Raw p) {L L' m} (f : Diag.Hom m (N.diag L) (N'.diag L'))
    (a : (N.strict.obj L).Hom (N'.strict.obj L')) (h : a.comp (N.toStrict L) = (N'.toStrict L').comp f.ho) (Q x) :
    hN'.toStage i E Q ((Bar.hom a).H i E x) = (tor A i E).map (f.app Q) (hN.toStage i E (m.1 Q) x) := by
  obtain ⟨y, rfl⟩ := hN.exists_ho i E x
  rw [toStage_cmp, Over.H_cmp, Fn.map_map, h, ← Fn.map_map, toStage_cmp, Fn.map_map, Fn.map_map]; rfl

theorem toStage_le {L} {Q Q' : P.Good L} (h : Q ≤ Q') (x) :
    hN.toStage i E Q' x = (tor A i E).map (N.res (st_le h)) (hN.toStage i E Q x) := by
  obtain ⟨y, rfl⟩ := hN.exists_ho i E x
  rw [toStage_cmp, toStage_cmp, Fn.map_map]
  have key {M M' : T2 A} (f g : M.Hom M') (k : M.Z →ₗ[A] M'.C) (h1 : ∀ x, k (M.d x) = g.c x - f.c x)
      (h2 : ∀ x, M'.d (k x) = g.z x - f.z x) y : (tor A i E).map f y = (tor A i E).map g y :=
    let φ := Over.some g M.free M'.free
    (Over.some f M.free M'.free).H_unique (f' := f) ⟨φ.toChain, φ.h + k ∘ₗ M.free.a2,
      fun x => by simp [φ.e1, Res.comm, h1]; abel, fun x => by simp [φ.e2, h2]; abel⟩ rfl y
  exact key ((N.diag L).π Q') ((N.res (st_le h)).comp ((N.diag L).π Q))
    ⟨⟨fun z => z.1.2 Q Q' ⟨h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun _ => rfl) (fun z => z.2.1 Q Q' h) y

noncomputable def realises {Ω : Type} {act : G → Ω → Ω} {dom : F.ι → Ω → Prop} {ok : F.ι → (Ω → E) → Prop}
    {Z : Sys A G F.ι} {null : ∀ B, Z.obj B → Prop} (cl : ∀ L, Z.obj L →ₗ[A] (Bar.res (N.strict.obj L)).H i E)
    (surj : ∀ L, Surjective (cl L)) (ker : ∀ L x, cl L x = 0 ↔ null L x)
    (res : ∀ {L L'} (h : L ≤ L') x, cl L' (Z.res h x) = (Bar.hom (N.strict.res h)).H i E (cl L x))
    (ρ : ∀ L g x, cl L (Z.ρ L g x) = (Bar.hom (N.strict.ρ L g)).H i E (cl L x))
    (anti : ∀ {L L'}, L ≤ L' → ∀ ω, dom L' ω → dom L ω)
    (R : Realises (F.stages P) (N.sys (tor A i E)) (fun _ x => x = 0) E act (fun a => dom a.L) fun a => ok a.L) :
    Realises F Z null E act dom ok where
  j B := R.j (st (default : P.Good B)) ∘ₗ (hN.toStage i E default).toLinearMap ∘ₗ cl B
  condition_apply_j {B} b _ := R.condition_apply_j (B := st (default : P.Good B)) b _
  surj {B} b f h := ((hN.toStage i E default).surjective.comp (surj B)).exists.1 (R.surj (B := st (default : P.Good B)) b f h)
  null_iff {B} b x :=
    ((hN.toStage i E default).map_eq_zero_iff.trans (ker B x)).symm.trans (R.null_iff (B := st (default : P.Good B)) b _)
  j_res {B B'} h b b' x ω hω := by
    obtain ⟨Q, l, l'⟩ := exists_ge_ge ((P.down h).1 default) default
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [res, hN.toStage_map i E hN (N.diagramRestriction h) _ rfl]
    refine (R.j_res (down_le h default) b b' _ ω hω).trans ?_
    have hω := anti h ω hω
    refine (R.j_res (st_le l) b b _ ω hω).symm.trans (.trans ?_ (R.j_res (st_le l') b b _ ω hω))
    exact congrArg (R.j (st Q) · ω) ((hN.toStage_le i E l _).symm.trans (hN.toStage_le i E l' _))
  j_ρ {B} b g hg g' hl x ω hω := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [ρ, hN.toStage_map i E hN (N.dρ B g') _ rfl]
    exact R.j_ρ (B := st (default : P.Good B)) b g hg g' hl _ ω hω

end Two.Raw

end ArtinSoluble.R
