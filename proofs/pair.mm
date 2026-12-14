${
  $d l A $.
  $d l B $.
  $d l F $.
  $d k A $.
  $d k B $.
  $d k F $.
  $d l k $.
  rmpaircb $p |- ( E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. F ) = (
    _I |` A ) ) <-> E. k e. ( B ^m B ) ( B C_ dom ( CC _D k ) /\ ( k o. F ) =
    ( _I |` A ) ) ) $=
    cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA cres wceq wa cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa vl vk cB cB cmap co vl
      cv vk cv wceq cB cc vl cv cdv co cdm wss cB cc vk cv cdv co cdm wss vl
      cv cF ccom cid cA cres wceq vk cv cF ccom cid cA cres wceq vl cv vk cv
      wceq cc vl cv cdv co cdm cc vk cv cdv co cdm cB vl cv vk cv wceq cc vl
      cv cdv co cc vk cv cdv co vl cv vk cv wceq vl cv vk cv cc cdv vl cv vk
      cv wceq id oveq2d dmeqd sseq2d vl cv vk cv wceq vl cv cF ccom vk cv cF
      ccom cid cA cres vl cv vk cv cF coeq1 eqeq1d anbi12d cbvrexv $.
$}

${
  $d l A $.
  $d l B $.
  $d l F $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d l d $.
  $d k ph $.
  $d k A $.
  $d k B $.
  $d k F $.
  $d k d $.
  $d k l $.
  rmpairinj.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC
    _D d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I
    |` A ) ) ) } $.
  rmpairinj.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmpairinj.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmpairinj.mem $e |- ( ph -> F e. C ) $.
  rmpairinj.ss $e |- ( ph -> B C_ CC ) $.
  $( Every paired candidate is injective, even before the extremal argument.
    $)
  rmpairinj $p |- ( ph -> F : A -1-1-> B ) $=
    wph cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa cA cB cF
      wf1 vk cB cB cmap co wph cB cc vl cv cdv co cdm wss vl cv cF ccom cid cA
      cres wceq wa vl cB cB cmap co wrex cB cc vk cv cdv co cdm wss vk cv cF
      ccom cid cA cres wceq wa vk cB cB cmap co wrex wph cA cB cC cF vd vl
      rmpairinj.def rmpairinj.oa rmpairinj.ob rmpairinj.mem rmcandleft cA cB
      vk cF vl rmpaircb sylib wph vk cv cB cB cmap co wcel cB cc vk cv cdv co
      cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cA cB cF vk cv wph cA cB
      cF wf vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom
      cid cA cres wceq wa wa wph cA cB cC cF vd vl rmpairinj.def rmpairinj.oa
      rmpairinj.ob rmpairinj.mem rmcandf adantr wph vk cv cB cB cmap co wcel
      cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cB cB
      cc vk cv wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv
      cF ccom cid cA cres wceq wa wa wa cB cB vk cv wph vk cv cB cB cmap co
      wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa simprl
      elmaprd wph cB cc wss vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm
      wss vk cv cF ccom cid cA cres wceq wa wa rmpairinj.ss adantr fssd wph vk
      cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA
      cres wceq wa wa wa cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres
      wceq wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF
      ccom cid cA cres wceq wa simprr simprd rmlinj rexlimddv $.
  rmpairinv.bij $e |- ( ph -> F : A -1-1-onto-> B ) $.
  $( Any surjective member has holomorphic inverse. The left inverse already
    has the correct domain. $)
  rmpairinv $p |- ( ph -> B C_ dom ( CC _D `' F ) ) $=
    wph cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa cB cc cF
      ccnv cdv co cdm wss vk cB cB cmap co wph cB cc vl cv cdv co cdm wss vl
      cv cF ccom cid cA cres wceq wa vl cB cB cmap co wrex cB cc vk cv cdv co
      cdm wss vk cv cF ccom cid cA cres wceq wa vk cB cB cmap co wrex wph cA
      cB cC cF vd vl rmpairinj.def rmpairinj.oa rmpairinj.ob rmpairinj.mem
      rmcandleft cA cB vk cF vl rmpaircb sylib wph vk cv cB cB cmap co wcel cB
      cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cA cB cF
      vk cv wph cA cB cF wf1o vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm
      wss vk cv cF ccom cid cA cres wceq wa wa rmpairinv.bij adantr wph vk cv
      cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres
      wceq wa wa wa cB cB cc vk cv wph vk cv cB cB cmap co wcel cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cB cB vk cv wph
      vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA
      cres wceq wa simprl elmaprd wph cB cc wss vk cv cB cB cmap co wcel cB cc
      vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa rmpairinj.ss
      adantr fssd wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk
      cv cF ccom cid cA cres wceq wa wa wa cB cc vk cv cdv co cdm wss vk cv cF
      ccom cid cA cres wceq wph vk cv cB cB cmap co wcel cB cc vk cv cdv co
      cdm wss vk cv cF ccom cid cA cres wceq wa simprr simpld wph vk cv cB cB
      cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq
      wa wa wa cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wph
      vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA
      cres wceq wa simprr simprd rmlinv rexlimddv $.
$}

${
  $d l A $.
  $d l B $.
  $d l F $.
  $d l T $.
  $d l Q $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d d T $.
  $d d Q $.
  $d l d $.
  $d k ph $.
  $d k A $.
  $d k B $.
  $d k F $.
  $d k d $.
  $d k l $.
  $d k C $.
  $d k T $.
  $d k Q $.
  rmpairup.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC
    _D d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I
    |` A ) ) ) } $.
  rmpairup.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmpairup.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmpairup.mem $e |- ( ph -> F e. C ) $.
  rmpairup.tf $e |- ( ph -> T : B --> B ) $.
  rmpairup.th $e |- ( ph -> B C_ dom ( CC _D T ) ) $.
  rmpairup.qf $e |- ( ph -> Q : A --> B ) $.
  rmpairup.qh $e |- ( ph -> A C_ dom ( CC _D Q ) ) $.
  rmpairup.qz $e |- ( ph -> ( Q ` 0 ) = 0 ) $.
  rmpairup.factor $e |- ( ph -> ( T o. Q ) = F ) $.
  $( If F factors through T and a normalized lift Q, replace the global left
    inverse k by k composed with T. The corrected map remains in the same
    family. $)
  rmpairup $p |- ( ph -> Q e. C ) $=
    wph cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa cQ cC
      wcel vk cB cB cmap co wph cB cc vl cv cdv co cdm wss vl cv cF ccom cid
      cA cres wceq wa vl cB cB cmap co wrex cB cc vk cv cdv co cdm wss vk cv
      cF ccom cid cA cres wceq wa vk cB cB cmap co wrex wph cA cB cC cF vd vl
      rmpairup.def rmpairup.oa rmpairup.ob rmpairup.mem rmcandleft cA cB vk cF
      vl rmpaircb sylib wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm
      wss vk cv cF ccom cid cA cres wceq wa wa wa cA cB cC cQ vk cv cT ccom vd
      vl rmpairup.def wph cA ccnfld ctopn cfv wcel vk cv cB cB cmap co wcel cB
      cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa rmpairup.oa
      adantr wph cB ccnfld ctopn cfv wcel vk cv cB cB cmap co wcel cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa rmpairup.ob adantr
      wph cA cB cQ wf vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk
      cv cF ccom cid cA cres wceq wa wa rmpairup.qf adantr wph cc0 cQ cfv cc0
      wceq vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom
      cid cA cres wceq wa wa rmpairup.qz adantr wph cA cc cQ cdv co cdm wss vk
      cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA
      cres wceq wa wa rmpairup.qh adantr wph vk cv cB cB cmap co wcel cB cc vk
      cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cB cB cB vk cv
      cT wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom
      cid cA cres wceq wa wa wa cB cB vk cv wph vk cv cB cB cmap co wcel cB cc
      vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa simprl elmaprd
      wph cB cB cT wf vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk
      cv cF ccom cid cA cres wceq wa wa rmpairup.tf adantr fcod wph vk cv cB
      cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres
      wceq wa wa wa cB cB cB cT vk cv wph cB cB cT wf vk cv cB cB cmap co wcel
      cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa
      rmpairup.tf adantr wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm
      wss vk cv cF ccom cid cA cres wceq wa wa wa cB cB vk cv wph vk cv cB cB
      cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq
      wa simprl elmaprd wph cB cc cT cdv co cdm wss vk cv cB cB cmap co wcel
      cB cc vk cv cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa
      rmpairup.th adantr wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm
      wss vk cv cF ccom cid cA cres wceq wa wa wa cB cc vk cv cdv co cdm wss
      vk cv cF ccom cid cA cres wceq wph vk cv cB cB cmap co wcel cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa simprr simpld rmancomp
      wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF ccom
      cid cA cres wceq wa wa wa vk cv cT ccom cQ ccom vk cv cT cQ ccom ccom
      cid cA cres vk cv cT cQ coass wph vk cv cB cB cmap co wcel cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa vk cv cT cQ ccom
      ccom vk cv cF ccom cid cA cres wph vk cv cB cB cmap co wcel cB cc vk cv
      cdv co cdm wss vk cv cF ccom cid cA cres wceq wa wa wa cT cQ ccom cF vk
      cv wph cT cQ ccom cF wceq vk cv cB cB cmap co wcel cB cc vk cv cdv co
      cdm wss vk cv cF ccom cid cA cres wceq wa wa rmpairup.factor adantr
      coeq2d wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss vk cv cF
      ccom cid cA cres wceq wa wa wa cB cc vk cv cdv co cdm wss vk cv cF ccom
      cid cA cres wceq wph vk cv cB cB cmap co wcel cB cc vk cv cdv co cdm wss
      vk cv cF ccom cid cA cres wceq wa simprr simprd eqtrd eqtrid rmnew
      rexlimddv $.
$}

${
  $d d A $.
  $d d B $.
  $d d F $.
  $d l A $.
  $d l B $.
  $d l F $.
  $d d l $.
  rmpairz.def $e |- C = { d e. ( B ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC
    _D d ) /\ E. l e. ( B ^m B ) ( B C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I
    |` A ) ) ) } $.
  rmpairz.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmpairz.ob $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmpairz.mem $e |- ( ph -> F e. C ) $.
  rmpairz.0 $e |- ( ph -> 0 e. A ) $.
  $( Zero is never a missing value of a member of the family. $)
  rmpairz $p |- ( ph -> 0 e. ran F ) $=
    wph cc0 cF cfv cc0 cF crn wph cA cB cC cF vd vl rmpairz.def rmpairz.oa
      rmpairz.ob rmpairz.mem rmcand0 wph cA cc0 cF wph cA cB cF wf cF cA wfn
      wph cA cB cC cF vd vl rmpairz.def rmpairz.oa rmpairz.ob rmpairz.mem
      rmcandf cA cB cF ffn syl rmpairz.0 fnfvelrnd eqeltrrd $.
$}
