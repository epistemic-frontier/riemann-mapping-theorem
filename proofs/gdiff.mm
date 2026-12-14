${
  $d w A $.
  $d w F $.
  $d w P $.
  rmangd.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangd.2 $e |- ( ph -> F : A --> CC ) $.
  rmangd.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangd.4 $e |- ( ph -> P e. A ) $.
  $( The difference quotient tends to the specified derivative. $)
  rmangd $p |- ( ph -> ( ( CC _D F ) ` P ) e. ( ( w e. ( A \ { P } ) |-> ( ( (
    F ` w ) - ( F ` P ) ) / ( w - P ) ) ) limCC P ) ) $=
    wph cP cA ccnfld ctopn cfv cc crest co cnt cfv cfv wcel cP cc cF cdv co
      cfv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cP climc co wcel wph cP cP cc cF cdv co cfv cc cF cdv co
      wbr cP cA ccnfld ctopn cfv cc crest co cnt cfv cfv wcel cP cc cF cdv co
      cfv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cP climc co wcel wa wph cP cc cF cdv co cdm wcel cP cP cc
      cF cdv co cfv cc cF cdv co wbr wph cA cc cF cdv co cdm cP rmangd.3
      rmangd.4 sseldd cc cF cdv co wfun cP cc cF cdv co cdm wcel cP cP cc cF
      cdv co cfv cc cF cdv co wbr wb cc cF cdv co cdm cc cc cF cdv co wf cc cF
      cdv co wfun cF dvfcn cc cF cdv co cdm cc cc cF cdv co ffun ax-mp cP cc
      cF cdv co funfvbrb ax-mp sylib wph vw cA cP cP cc cF cdv co cfv cc
      ccnfld ctopn cfv cc crest co cF vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt ccnfld ctopn cfv ccnfld ctopn cfv
      cc crest co eqid ccnfld ctopn cfv eqid vw cA cP csn cdif vw cv cF cfv cP
      cF cfv cmin co vw cv cP cmin co cdiv co cmpt eqid wph cc ssidd rmangd.2
      wph cA rmangd.1 rmanopss eldv mpbid simprd $.
  $( The derivative at the base point is a complex number. $)
  rmangdc $p |- ( ph -> ( ( CC _D F ) ` P ) e. CC ) $=
    wph cc cF cdv co cdm cc cP cc cF cdv co cc cF cdv co cdm cc cc cF cdv co
      wf wph cF dvfcn a1i wph cA cc cF cdv co cdm cP rmangd.3 rmangd.4 sseldd
      ffvelcdmd $.
$}

${
  $d w d u q $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w T $.
  $d d A $.
  $d d F $.
  $d d P $.
  $d d T $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u T $.
  $d q A $.
  $d q F $.
  $d q P $.
  $d q T $.
  $d w ph $.
  $d d ph $.
  $d u ph $.
  $d q ph $.
  rmangapprox.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangapprox.2 $e |- ( ph -> F : A --> CC ) $.
  rmangapprox.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangapprox.4 $e |- ( ph -> P e. A ) $.
  rmangapprox.5 $e |- ( ph -> T e. RR+ ) $.
  $( At any prescribed positive tolerance the difference quotient stays close
    to the derivative on a punctured neighborhood. $)
  rmangapprox $p |- ( ph -> E. d e. RR+ A. u e. ( A \ { P } ) ( ( u =/= P /\ (
    abs ` ( u - P ) ) < d ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F `
    w ) - ( F ` P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < T ) )
    $=
    wph vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv vq cv clt wbr wi vu cA cP csn
      cdif wral vd crp wrex vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr
      wi vu cA cP csn cdif wral vd crp wrex vq crp cT vq cv cT wceq vu cv cP
      wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif
      vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc
      cF cdv co cfv cmin co cabs cfv vq cv clt wbr wi vu cA cP csn cdif wral
      vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP
      csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu cA cP csn cdif
      wral vd crp vq cv cT wceq vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv vq cv
      clt wbr wi vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu cA cP
      csn cdif vq cv cT wceq vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co
      cabs cfv vq cv clt wbr vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co
      cabs cfv cT clt wbr vu cv cP wne vu cv cP cmin co cabs cfv vd cv clt wbr
      wa vq cv cT vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv clt
      breq2 imbi2d ralbidv rexbidv wph cP cc cF cdv co cfv cc wcel vu cv cP
      wne vu cv cP cmin co cabs cfv vd cv clt wbr wa vu cv vw cA cP csn cdif
      vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc
      cF cdv co cfv cmin co cabs cfv vq cv clt wbr wi vu cA cP csn cdif wral
      vd crp wrex vq crp wral wph cP cc cF cdv co cfv vw cA cP csn cdif vw cv
      cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cP climc co wcel
      cP cc cF cdv co cfv cc wcel vu cv cP wne vu cv cP cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv vq cv
      clt wbr wi vu cA cP csn cdif wral vd crp wrex vq crp wral wa wph vw cA
      cP cF rmangapprox.1 rmangapprox.2 rmangapprox.3 rmangapprox.4 rmangd wph
      vq vd vu cA cP csn cdif cP cP cc cF cdv co cfv vw cA cP csn cdif vw cv
      cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt wph vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cc wph vw
      cv cP cA cF rmangapprox.2 wph cA rmangapprox.1 rmanopss rmangapprox.4
      dvlem fmpttd wph cA cP csn cdif cA cc wph cA cP csn difssd wph cA
      rmangapprox.1 rmanopss sstrd wph cA cc cP wph cA rmangapprox.1 rmanopss
      rmangapprox.4 sseldd ellimc3 mpbid simprd rmangapprox.5 rspcdva $.
$}

${
  $d w u $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w T $.
  $d w D $.
  $d w X $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u T $.
  $d u D $.
  $d u X $.
  rmangerr.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangerr.2 $e |- ( ph -> F : A --> CC ) $.
  rmangerr.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangerr.4 $e |- ( ph -> P e. A ) $.
  rmangerr.5 $e |- ( ph -> T e. RR+ ) $.
  rmangerr.6 $e |- ( ph -> A. u e. ( A \ { P } ) ( ( u =/= P /\ ( abs ` ( u -
    P ) ) < D ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F ` w ) - ( F `
    P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < T ) ) $.
  rmangerr.7 $e |- ( ph -> X e. A ) $.
  rmangerr.8 $e |- ( ph -> X =/= P ) $.
  rmangerr.9 $e |- ( ph -> ( abs ` ( X - P ) ) < D ) $.
  $( Remove the maps-to notation from the estimate at a nearby point distinct
    from the center. $)
  rmangerr $p |- ( ph -> ( abs ` ( ( ( ( F ` X ) - ( F ` P ) ) / ( X - P ) ) -
    ( ( CC _D F ) ` P ) ) ) < T ) $=
    wph cX vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cX cF cfv cP cF
      cfv cmin co cX cP cmin co cdiv co cP cc cF cdv co cfv cmin co cabs cfv
      cT clt wph cX vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cX cF cfv cP cF cfv
      cmin co cX cP cmin co cdiv co cP cc cF cdv co cfv cmin co cabs wph cX vw
      cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co
      cmpt cfv cX cF cfv cP cF cfv cmin co cX cP cmin co cdiv co cP cc cF cdv
      co cfv cmin wph vw cX vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co
      cdiv co cX cF cfv cP cF cfv cmin co cX cP cmin co cdiv co cA cP csn cdif
      vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv
      co cmpt cc vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt eqid vw cv cX wceq vw cv cF cfv cP cF cfv cmin co
      cX cF cfv cP cF cfv cmin co vw cv cP cmin co cX cP cmin co cdiv vw cv cX
      wceq vw cv cF cfv cX cF cfv cP cF cfv cmin vw cv cX cF fveq2 oveq1d vw
      cv cX cP cmin oveq1 oveq12d wph cX cA cP rmangerr.7 rmangerr.8 eldifsnd
      wph wph cX cA cP csn cdif wcel cX cF cfv cP cF cfv cmin co cX cP cmin co
      cdiv co cc wcel wph id wph cX cA cP rmangerr.7 rmangerr.8 eldifsnd wph
      cX cP cA cF rmangerr.2 wph cA rmangerr.1 rmanopss rmangerr.4 dvlem
      syl2anc fvmptd3 oveq1d fveq2d wph cX cP wne cX cP cmin co cabs cfv cD
      clt wbr wa cX vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr
      wph cX cP wne cX cP cmin co cabs cfv cD clt wbr rmangerr.8 rmangerr.9
      jca wph vu cv cP wne vu cv cP cmin co cabs cfv cD clt wbr wa vu cv vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr wi cX cP wne cX cP
      cmin co cabs cfv cD clt wbr wa cX vw cA cP csn cdif vw cv cF cfv cP cF
      cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin
      co cabs cfv cT clt wbr wi vu cA cP csn cdif cX vu cv cX wceq vu cv cP
      wne vu cv cP cmin co cabs cfv cD clt wbr wa cX cP wne cX cP cmin co cabs
      cfv cD clt wbr wa vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co
      vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv
      cT clt wbr cX vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt wbr
      vu cv cX wceq vu cv cP wne cX cP wne vu cv cP cmin co cabs cfv cD clt
      wbr cX cP cmin co cabs cfv cD clt wbr vu cv cX cP neeq1 vu cv cX wceq vu
      cv cP cmin co cabs cfv cX cP cmin co cabs cfv cD clt vu cv cX wceq vu cv
      cP cmin co cX cP cmin co cabs vu cv cX cP cmin oveq1 fveq2d breq1d
      anbi12d vu cv cX wceq vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv
      cmin co vw cv cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co
      cabs cfv cX vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP
      cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT clt vu
      cv cX wceq vu cv vw cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv
      cP cmin co cdiv co cmpt cfv cP cc cF cdv co cfv cmin co cX vw cA cP csn
      cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cP
      cc cF cdv co cfv cmin co cabs vu cv cX wceq vu cv vw cA cP csn cdif vw
      cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt cfv cX vw cA
      cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co cmpt
      cfv cP cc cF cdv co cfv cmin vu cv cX vw cA cP csn cdif vw cv cF cfv cP
      cF cfv cmin co vw cv cP cmin co cdiv co cmpt fveq2 oveq1d fveq2d breq1d
      imbi12d rmangerr.6 wph cX cA cP rmangerr.7 rmangerr.8 eldifsnd rspcdva
      mpd eqbrtrrd $.
$}
