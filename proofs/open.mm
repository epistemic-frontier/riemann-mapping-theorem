${
  $d r A $.
  $d r P $.
  rmrtball.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtball.p $e |- ( ph -> P e. A ) $.
  $( Every point of an open complex set is the center of an included ball of
    positive radius. $)
  rmrtball $p |- ( ph -> E. r e. RR+ ( P ( ball ` ( abs o. - ) ) r ) C_ A ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cA ccnfld ctopn cfv wcel cP cA wcel
      cP vr cv cabs cmin ccom cbl cfv co cA wss vr crp wrex cabs cmin ccom cc
      cxmet cfv wcel wph cnxmet a1i rmrtball.o rmrtball.p vr cA cabs cmin ccom
      cP ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopn
      mopni2 syl3anc $.
$}

${
  rmrtelball.p $e |- ( ph -> P e. CC ) $.
  rmrtelball.r $e |- ( ph -> R e. RR+ ) $.
  rmrtelball.z $e |- ( ph -> Z e. CC ) $.
  $( Membership in the open metric ball in terms of the complex modulus. $)
  rmrtelball $p |- ( ph -> ( Z e. ( P ( ball ` ( abs o. - ) ) R ) <-> ( abs `
    ( Z - P ) ) < R ) ) $=
    wph cZ cP cR cabs cmin ccom cbl cfv co wcel cZ cP cabs cmin ccom co cR clt
      wbr cZ cP cmin co cabs cfv cR clt wbr wph cabs cmin ccom cc cxmet cfv
      wcel cR cxr wcel wa cP cc wcel cZ cc wcel wa cZ cP cR cabs cmin ccom cbl
      cfv co wcel cZ cP cabs cmin ccom co cR clt wbr wb wph cabs cmin ccom cc
      cxmet cfv wcel cR cxr wcel cabs cmin ccom cc cxmet cfv wcel wph cnxmet
      a1i wph cR rmrtelball.r rpxrd jca wph cP cc wcel cZ cc wcel rmrtelball.p
      rmrtelball.z jca cZ cabs cmin ccom cP cR cc elbl3 syl2anc wph cZ cP cabs
      cmin ccom co cZ cP cmin co cabs cfv cR clt wph cZ cc wcel cP cc wcel cZ
      cP cabs cmin ccom co cZ cP cmin co cabs cfv wceq rmrtelball.z
      rmrtelball.p cZ cP cabs cmin ccom cabs cmin ccom eqid cnmetdval syl2anc
      breq1d bitrd $.
$}

${
  rmrthalfin.r $e |- ( ph -> R e. RR+ ) $.
  rmrthalfin.i $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) R ) C_ A ) $.
  $( Half of an interior radius is a positive real point of the set. $)
  rmrthalfin $p |- ( ph -> ( R / 2 ) e. A ) $=
    wph cc0 cR cabs cmin ccom cbl cfv co cA cR c2 cdiv co rmrthalfin.i wph cR
      c2 cdiv co cc0 cR cabs cmin ccom cbl cfv co wcel cR c2 cdiv co cc0 cmin
      co cabs cfv cR clt wbr wph cR c2 cdiv co cc0 cmin co cabs cfv cR c2 cdiv
      co cR clt wph cR c2 cdiv co cc0 cmin co cabs cfv cR c2 cdiv co cabs cfv
      cR c2 cdiv co wph cR c2 cdiv co cc0 cmin co cR c2 cdiv co cabs wph cR c2
      cdiv co wph cR c2 cdiv co wph cR rmrthalfin.r rphalfcld rpcnd subid1d
      fveq2d wph cR c2 cdiv co wph cR c2 cdiv co wph cR rmrthalfin.r rphalfcld
      rpred wph cR c2 cdiv co wph cR rmrthalfin.r rphalfcld rpge0d absidd
      eqtrd wph cR rmrthalfin.r rphalfltd eqbrtrd wph cc0 cR cR c2 cdiv co wph
      0cnd rmrthalfin.r wph cR c2 cdiv co wph cR rmrthalfin.r rphalfcld rpcnd
      rmrtelball mpbird sseldd $.
$}

${
  $d x A $.
  $d x r $.
  $d r A $.
  rmrtother.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtother.p $e |- ( ph -> 0 e. A ) $.
  $( An open complex neighbourhood of zero contains a nonzero point. $)
  rmrtother $p |- ( ph -> E. x e. A x =/= 0 ) $=
    wph cc0 vr cv cabs cmin ccom cbl cfv co cA wss vr crp wrex vx cv cc0 wne
      vx cA wrex wph cA cc0 vr rmrtother.o rmrtother.p rmrtball cc0 vr cv cabs
      cmin ccom cbl cfv co cA wss vx cv cc0 wne vx cA wrex vr crp vr cv crp
      wcel cc0 vr cv cabs cmin ccom cbl cfv co cA wss wa vr cv c2 cdiv co cA
      wcel vr cv c2 cdiv co cc0 wne vx cv cc0 wne vx cA wrex vr cv crp wcel
      cc0 vr cv cabs cmin ccom cbl cfv co cA wss wa cA vr cv vr cv crp wcel
      cc0 vr cv cabs cmin ccom cbl cfv co cA wss simpl vr cv crp wcel cc0 vr
      cv cabs cmin ccom cbl cfv co cA wss simpr rmrthalfin vr cv crp wcel cc0
      vr cv cabs cmin ccom cbl cfv co cA wss wa vr cv c2 cdiv co vr cv crp
      wcel cc0 vr cv cabs cmin ccom cbl cfv co cA wss wa vr cv vr cv crp wcel
      cc0 vr cv cabs cmin ccom cbl cfv co cA wss simpl rphalfcld rpne0d vx cv
      cc0 wne vr cv c2 cdiv co cc0 wne vx vr cv c2 cdiv co cA vx cv vr cv c2
      cdiv co cc0 neeq1 rspcev syl2anc rexlimiva syl $.
$}
