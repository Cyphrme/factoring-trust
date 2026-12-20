# Slim structural contract for docs/paper-1-blueprint.yaml.
# Validate with:
#   nickel export docs/paper-1-blueprint.yaml --apply-contract docs/paper-1-blueprint.ncl
#
# Machine-checks structural integrity ONLY (no prose/cadence micromanagement):
#   I1 Acyclic exposition order: every `requires` of section k is `provides`-ed earlier
#   I2 Unique section & unit IDs; every `mechanized` unit names >=1 Lean decl,
#      every `cited` unit names >=1 BibTeX key
#   I3 Deliverable completeness: union of section `provides` equals `deliverables`
#   I4 Coinage budget: exactly one coinage (`monimograph`), introduced in a valid section
#   I5 Length sanity: sum of section target_pp <= meta.max_pp (LMCS 50 pp soft cap)

let NonEmpty = std.contract.custom (fun _l v =>
  if std.is_string v && std.string.length v > 0 then 'Ok v
  else 'Error { message = "non-empty string required" }
) in

let OneOf = fun allowed name => std.contract.custom (fun _l v =>
  if std.is_string v && std.array.elem v allowed then 'Ok v
  else 'Error {
    message = "%{name}: expected one of %{std.string.join "|" allowed}, got %{std.to_string v}"
  }
) in

let Grade = OneOf ["mechanized", "cited", "modeling", "reasoning", "analogy"] "grade" in
let Kind = OneOf ["definition", "theorem", "proposition", "corollary", "lemma", "example", "table", "figure", "remark", "synthesis"] "kind" in

let Unit = {
  id | NonEmpty,
  kind | Kind,
  title | NonEmpty,
  grade | Grade,
  lean | Array NonEmpty | default = [],
  cites | Array NonEmpty | default = [],
  summary | NonEmpty,
} in

let Section = {
  id | NonEmpty,
  title | NonEmpty,
  target_pp | Number,
  reader_can_say | NonEmpty,
  requires | Array NonEmpty | default = [],
  provides | Array NonEmpty,
  units | Array Unit,
} in

let Coinage = {
  term | NonEmpty,
  greek | NonEmpty,
  introduced_in | NonEmpty,
  gloss | NonEmpty,
  contrast | NonEmpty,
} in

let uniq = fun xs =>
  std.array.length xs == std.array.length (
    std.array.fold_left (fun acc x => if std.array.elem x acc then acc else acc @ [x]) [] xs
  ) in

let Paper1Blueprint = std.contract.custom (fun _l v =>
  let secs = v.sections in
  let _shape = std.array.fold_left (fun acc s => std.deep_seq (s | Section) acc) null secs in
  let _coins = std.array.fold_left (fun acc c => std.deep_seq (c | Coinage) acc) null v.coinages in
  let sids = std.array.map (fun s => s.id) secs in
  let uids = std.array.flat_map (fun s => std.array.map (fun u => u.id) s.units) secs in

  # I1: Acyclic exposition order
  let order_bad = (std.array.fold_left (fun st s =>
      let missing = std.array.filter (fun r => !(std.array.elem r st.have)) s.requires in
      let msgs = std.array.map (fun r => "%{s.id} requires %{r} before it is provided") missing in
      { have = st.have @ s.provides, bad = st.bad @ msgs })
    { have = [], bad = [] } secs).bad in

  # I2: Backing discipline on units
  let all_units = std.array.flat_map (fun s => s.units) secs in
  let mech_bad = std.array.filter (fun u => u.grade == "mechanized" && std.array.length u.lean == 0) all_units in
  let cite_bad = std.array.filter (fun u => u.grade == "cited" && std.array.length u.cites == 0) all_units in

  # I3: Deliverable completeness
  let provided = std.array.flat_map (fun s => s.provides) secs in
  let missing_deliv = std.array.filter (fun d => !(std.array.elem d provided)) v.deliverables in
  let extra_prov = std.array.filter (fun p => !(std.array.elem p v.deliverables)) provided in

  # I4: Coinage budget (Paper 1 introduces strictly one coinage: monimograph)
  let coin_ok =
    std.array.length v.coinages == 1
    && (std.array.first v.coinages).term == "monimograph"
    && std.array.elem (std.array.first v.coinages).introduced_in sids in

  # I5: Page budget sanity
  let total_pp = std.array.fold_left (fun acc s => acc + s.target_pp) 0 secs in

  std.seq _shape (std.seq _coins (
    if !(uniq sids) then 'Error { message = "duplicate section id" }
    else if !(uniq uids) then 'Error { message = "duplicate unit id" }
    else if std.array.length order_bad > 0 then 'Error { message = "I1 order error: %{std.string.join "; " order_bad}" }
    else if std.array.length mech_bad > 0 then 'Error { message = "I2 mechanized unit missing lean decls: %{(std.array.first mech_bad).id}" }
    else if std.array.length cite_bad > 0 then 'Error { message = "I2 cited unit missing bib keys: %{(std.array.first cite_bad).id}" }
    else if std.array.length missing_deliv > 0 then 'Error { message = "I3 missing deliverables: %{std.string.join ", " missing_deliv}" }
    else if std.array.length extra_prov > 0 then 'Error { message = "I3 undeclared provides: %{std.string.join ", " extra_prov}" }
    else if !coin_ok then 'Error { message = "I4 coinage rule failed: Paper 1 must introduce strictly 'monimograph' in a valid section" }
    else if total_pp > v.meta.max_pp then 'Error { message = "I5 total_pp (%{std.to_string total_pp}) exceeds max_pp (%{std.to_string v.meta.max_pp})" }
    else 'Ok v
  ))
) in

Paper1Blueprint
