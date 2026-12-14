${
  rmrtradius.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtradius.2 $e |- ( ph -> S e. RR+ ) $.
  rmrtradius.3 $e |- ( ph -> X e. CC ) $.
  rmrtradius.4 $e |- ( ph -> R <_ S ) $.
  $( Monotonicity of complex disks in the radius. $)
  rmrtradius $p |- ( ph -> ( X ( ball ` ( abs o. - ) ) R ) C_ ( X ( ball ` (
    abs o. - ) ) S ) ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cX cc wcel wa cR cxr wcel cS cxr wcel
      wa cR cS cle wbr cX cR cabs cmin ccom cbl cfv co cX cS cabs cmin ccom
      cbl cfv co wss wph cabs cmin ccom cc cxmet cfv wcel cX cc wcel cabs cmin
      ccom cc cxmet cfv wcel wph cnxmet a1i rmrtradius.3 jca wph cR cxr wcel
      cS cxr wcel wph cR rmrtradius.1 rpxrd wph cS rmrtradius.2 rpxrd jca
      rmrtradius.4 cabs cmin ccom cX cR cS cc ssbl syl3anc $.
$}

${
  rmrthalfdisk.1 $e |- ( ph -> X e. CC ) $.
  rmrthalfdisk.2 $e |- ( ph -> R e. RR+ ) $.
  rmrthalfdisk.3 $e |- ( ph -> Y e. ( X ( ball ` ( abs o. - ) ) ( R / 2 ) ) )
    $.
  $( At any point of the half disk the disk of half the radius remains in the
    original disk. $)
  rmrthalfdisk $p |- ( ph -> ( Y ( ball ` ( abs o. - ) ) ( R / 2 ) ) C_ ( X (
    ball ` ( abs o. - ) ) R ) ) $=
    wph cabs cmin ccom cc cxmet cfv wcel cY cc wcel cX cc wcel w3a cR c2 cdiv
      co cr wcel cR cr wcel cY cX cabs cmin ccom co cR cR c2 cdiv co cmin co
      cle wbr w3a cY cR c2 cdiv co cabs cmin ccom cbl cfv co cX cR cabs cmin
      ccom cbl cfv co wss wph cabs cmin ccom cc cxmet cfv wcel cY cc wcel cX
      cc wcel cabs cmin ccom cc cxmet cfv wcel wph cnxmet a1i wph cX cR c2
      cdiv co cabs cmin ccom cbl cfv co cc cY wph cX cR c2 cdiv co
      rmrthalfdisk.1 wph cR rmrthalfdisk.2 rphalfcld rmanbss rmrthalfdisk.3
      sseldd rmrthalfdisk.1 3jca wph cR c2 cdiv co cr wcel cR cr wcel cY cX
      cabs cmin ccom co cR cR c2 cdiv co cmin co cle wbr wph cR c2 cdiv co wph
      cR rmrthalfdisk.2 rphalfcld rpred wph cR rmrthalfdisk.2 rpred wph cY cX
      cabs cmin ccom co cR c2 cdiv co cR cR c2 cdiv co cmin co cle wph cY cX
      cabs cmin ccom co cY cX cmin co cabs cfv cR c2 cdiv co cle wph cY cc
      wcel cX cc wcel cY cX cabs cmin ccom co cY cX cmin co cabs cfv wceq wph
      cX cR c2 cdiv co cabs cmin ccom cbl cfv co cc cY wph cX cR c2 cdiv co
      rmrthalfdisk.1 wph cR rmrthalfdisk.2 rphalfcld rmanbss rmrthalfdisk.3
      sseldd rmrthalfdisk.1 cY cX cabs cmin ccom cabs cmin ccom eqid cnmetdval
      syl2anc wph cY cX cmin co cabs cfv cR c2 cdiv co wph cY cX cmin co wph
      cY cX wph cX cR c2 cdiv co cabs cmin ccom cbl cfv co cc cY wph cX cR c2
      cdiv co rmrthalfdisk.1 wph cR rmrthalfdisk.2 rphalfcld rmanbss
      rmrthalfdisk.3 sseldd rmrthalfdisk.1 subcld abscld wph cR c2 cdiv co wph
      cR rmrthalfdisk.2 rphalfcld rpred wph cY cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co wcel cY cX cmin co cabs cfv cR c2 cdiv co clt wbr
      rmrthalfdisk.3 wph cX cR c2 cdiv co cY rmrthalfdisk.1 wph cR
      rmrthalfdisk.2 rphalfcld wph cX cR c2 cdiv co cabs cmin ccom cbl cfv co
      cc cY wph cX cR c2 cdiv co rmrthalfdisk.1 wph cR rmrthalfdisk.2
      rphalfcld rmanbss rmrthalfdisk.3 sseldd rmanbel mpbid ltled eqbrtrd wph
      cR cc wcel cR cR c2 cdiv co cmin co cR c2 cdiv co wceq wph cR
      rmrthalfdisk.2 rpcnd cR subhalfhalf syl breqtrrd 3jca cabs cmin ccom cY
      cX cR c2 cdiv co cR cc blss2 syl2anc $.
$}

${
  $d j k m z w $.
  $d j A $.
  $d j D $.
  $d j R $.
  $d k A $.
  $d k D $.
  $d k R $.
  $d m A $.
  $d m D $.
  $d m R $.
  $d z A $.
  $d z D $.
  $d z R $.
  $d w A $.
  $d w D $.
  $d w R $.
  $d j ph $.
  $d k ph $.
  $d m ph $.
  $d w ph $.
  rmrtsmallevent.1 $e |- ( ph -> A C_ CC ) $.
  rmrtsmallevent.2 $e |- ( ph -> R e. RR+ ) $.
  rmrtsmallevent.3 $e |- ( ph -> A. z e. A ( z ( ball ` ( abs o. - ) ) R ) C_
    D ) $.
  $( A fixed positive radius works down the whole tail of the reciprocal
    integer sequence. $)
  rmrtsmallevent $p |- ( ph -> E. j e. NN A. k e. ( ZZ>= ` j ) A. m e. ( ZZ>=
    ` k ) A. z e. A ( z ( ball ` ( abs o. - ) ) ( 1 / k ) ) C_ D ) $=
    wph c1 vj cv cdiv co cR clt wbr vj cn wrex vz cv c1 vk cv cdiv co cabs
      cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv
      cuz cfv wral vj cn wrex wph cR crp wcel c1 vj cv cdiv co cR clt wbr vj
      cn wrex rmrtsmallevent.2 cR vj rpgtrecnn syl wph c1 vj cv cdiv co cR clt
      wbr vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral
      vm vk cv cuz cfv wral vk vj cv cuz cfv wral vj cn wph vj cv cn wcel wa
      c1 vj cv cdiv co cR clt wbr vz cv c1 vk cv cdiv co cabs cmin ccom cbl
      cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wph
      vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vz cv c1 vk cv cdiv co
      cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj
      cv cuz cfv wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj
      cv cuz cfv wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD
      wss vz cA wral vm vk cv cuz cfv wph vj cv cn wcel wa c1 vj cv cdiv co cR
      clt wbr wa vk cv vj cv cuz cfv wcel wa vw cv c1 vk cv cdiv co cabs cmin
      ccom cbl cfv co cD wss vw cA wral vz cv c1 vk cv cdiv co cabs cmin ccom
      cbl cfv co cD wss vz cA wral wph vj cv cn wcel wa c1 vj cv cdiv co cR
      clt wbr wa vk cv vj cv cuz cfv wcel wa vw cv c1 vk cv cdiv co cabs cmin
      ccom cbl cfv co cD wss vw cA wph vj cv cn wcel wa c1 vj cv cdiv co cR
      clt wbr wa vk cv vj cv cuz cfv wcel wa vw cv cA wcel wa vw cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co vw cv cR cabs cmin ccom cbl cfv co cD
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel wa vw cv cA wcel wa c1 vk cv cdiv co cR vw cv wph vj cv cn wcel wa
      c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv cdiv
      co crp wcel vw cv cA wcel wph vj cv cn wcel wa c1 vj cv cdiv co cR clt
      wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv c1 crp wcel wph vj cv cn
      wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa 1rp
      a1i wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz
      cfv wcel wa vk cv wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk
      cv vj cv cuz cfv wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel vk cv cn
      wcel wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vj cv cn wcel
      vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa vj cv cn wcel c1 vj cv
      cdiv co cR clt wbr wph vj cv cn wcel simpr adantr adantr wph vj cv cn
      wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel simpr vk
      cv vj cv eluznn syl2anc nnrpd rpdivcld adantr wph vj cv cn wcel wa c1 vj
      cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa cR crp wcel vw cv
      cA wcel wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa cR crp wcel
      vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa cR crp wcel c1 vj cv cdiv
      co cR clt wbr wph cR crp wcel vj cv cn wcel rmrtsmallevent.2 adantr
      adantr adantr adantr wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa
      vk cv vj cv cuz cfv wcel wa cA cc vw cv wph vj cv cn wcel wa c1 vj cv
      cdiv co cR clt wbr wa cA cc wss vk cv vj cv cuz cfv wcel wph vj cv cn
      wcel wa cA cc wss c1 vj cv cdiv co cR clt wbr wph cA cc wss vj cv cn
      wcel rmrtsmallevent.1 adantr adantr adantr sselda wph vj cv cn wcel wa
      c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv cdiv
      co cR cle wbr vw cv cA wcel wph vj cv cn wcel wa c1 vj cv cdiv co cR clt
      wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv cdiv co cR wph vj cv cn wcel
      wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv
      cdiv co wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv
      cuz cfv wcel wa c1 vk cv c1 crp wcel wph vj cv cn wcel wa c1 vj cv cdiv
      co cR clt wbr wa vk cv vj cv cuz cfv wcel wa 1rp a1i wph vj cv cn wcel
      wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vk cv wph
      vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel
      wa vj cv cn wcel vk cv vj cv cuz cfv wcel vk cv cn wcel wph vj cv cn
      wcel wa c1 vj cv cdiv co cR clt wbr wa vj cv cn wcel vk cv vj cv cuz cfv
      wcel wph vj cv cn wcel wa vj cv cn wcel c1 vj cv cdiv co cR clt wbr wph
      vj cv cn wcel simpr adantr adantr wph vj cv cn wcel wa c1 vj cv cdiv co
      cR clt wbr wa vk cv vj cv cuz cfv wcel simpr vk cv vj cv eluznn syl2anc
      nnrpd rpdivcld rpred wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa
      vk cv vj cv cuz cfv wcel wa cR wph vj cv cn wcel wa c1 vj cv cdiv co cR
      clt wbr wa cR crp wcel vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa cR
      crp wcel c1 vj cv cdiv co cR clt wbr wph cR crp wcel vj cv cn wcel
      rmrtsmallevent.2 adantr adantr adantr rpred wph vj cv cn wcel wa c1 vj
      cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv cdiv co c1
      vj cv cdiv co cR wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk
      cv vj cv cuz cfv wcel wa c1 vk cv cdiv co wph vj cv cn wcel wa c1 vj cv
      cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vk cv c1 crp wcel
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel wa 1rp a1i wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk
      cv vj cv cuz cfv wcel wa vk cv wph vj cv cn wcel wa c1 vj cv cdiv co cR
      clt wbr wa vk cv vj cv cuz cfv wcel wa vj cv cn wcel vk cv vj cv cuz cfv
      wcel vk cv cn wcel wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa
      vj cv cn wcel vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa vj cv cn
      wcel c1 vj cv cdiv co cR clt wbr wph vj cv cn wcel simpr adantr adantr
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel simpr vk cv vj cv eluznn syl2anc nnrpd rpdivcld rpred wph vj cv cn
      wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa c1 vj
      cv cdiv co wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj
      cv cuz cfv wcel wa c1 vj cv c1 crp wcel wph vj cv cn wcel wa c1 vj cv
      cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa 1rp a1i wph vj cv cn
      wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vj cv
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vj cv cn wcel vk cv
      vj cv cuz cfv wcel wph vj cv cn wcel wa vj cv cn wcel c1 vj cv cdiv co
      cR clt wbr wph vj cv cn wcel simpr adantr adantr nnrpd rpdivcld rpred
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel wa cR wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa cR crp
      wcel vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa cR crp wcel c1 vj cv
      cdiv co cR clt wbr wph cR crp wcel vj cv cn wcel rmrtsmallevent.2 adantr
      adantr adantr rpred wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa
      vk cv vj cv cuz cfv wcel wa vj cv vk cv cle wbr c1 vk cv cdiv co c1 vj
      cv cdiv co cle wbr wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa
      vk cv vj cv cuz cfv wcel wa vk cv vj cv cuz cfv wcel vj cv vk cv cle wbr
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel simpr vj cv vk cv eluzle syl wph vj cv cn wcel wa c1 vj cv cdiv co
      cR clt wbr wa vk cv vj cv cuz cfv wcel wa vj cv vk cv wph vj cv cn wcel
      wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vj cv wph
      vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vj cv cn wcel vk cv vj
      cv cuz cfv wcel wph vj cv cn wcel wa vj cv cn wcel c1 vj cv cdiv co cR
      clt wbr wph vj cv cn wcel simpr adantr adantr nnrpd wph vj cv cn wcel wa
      c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vk cv wph vj
      cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa
      vj cv cn wcel vk cv vj cv cuz cfv wcel vk cv cn wcel wph vj cv cn wcel
      wa c1 vj cv cdiv co cR clt wbr wa vj cv cn wcel vk cv vj cv cuz cfv wcel
      wph vj cv cn wcel wa vj cv cn wcel c1 vj cv cdiv co cR clt wbr wph vj cv
      cn wcel simpr adantr adantr wph vj cv cn wcel wa c1 vj cv cdiv co cR clt
      wbr wa vk cv vj cv cuz cfv wcel simpr vk cv vj cv eluznn syl2anc nnrpd
      lerecd mpbid wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa c1 vj
      cv cdiv co cR clt wbr vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa c1
      vj cv cdiv co cR clt wbr simpr adantr lelttrd ltled adantr rmrtradius
      wph vj cv cn wcel wa c1 vj cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv
      wcel wa vw cv cA wcel wa vz cv cR cabs cmin ccom cbl cfv co cD wss vw cv
      cR cabs cmin ccom cbl cfv co cD wss vz cA vw cv vz cv vw cv wceq vz cv
      cR cabs cmin ccom cbl cfv co vw cv cR cabs cmin ccom cbl cfv co cD vz cv
      vw cv cR cabs cmin ccom cbl cfv oveq1 sseq1d wph vj cv cn wcel wa c1 vj
      cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vz cv cR cabs cmin
      ccom cbl cfv co cD wss vz cA wral vw cv cA wcel wph vj cv cn wcel wa c1
      vj cv cdiv co cR clt wbr wa vz cv cR cabs cmin ccom cbl cfv co cD wss vz
      cA wral vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa vz cv cR cabs cmin
      ccom cbl cfv co cD wss vz cA wral c1 vj cv cdiv co cR clt wbr wph vz cv
      cR cabs cmin ccom cbl cfv co cD wss vz cA wral vj cv cn wcel
      rmrtsmallevent.3 adantr adantr adantr adantr wph vj cv cn wcel wa c1 vj
      cv cdiv co cR clt wbr wa vk cv vj cv cuz cfv wcel wa vw cv cA wcel simpr
      rspcdva sstrd ralrimiva vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co
      cD wss vw cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz vw cA
      vz cv vw cv wceq vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co vw cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD vz cv vw cv c1 vk cv cdiv
      co cabs cmin ccom cbl cfv oveq1 sseq1d cbvralv sylibr ralrimivw
      ralrimiva ex reximdva mpd $.
$}

${
  $d j k m z r $.
  $d j A $.
  $d j D $.
  $d k A $.
  $d k D $.
  $d m A $.
  $d m D $.
  $d z A $.
  $d z D $.
  $d r A $.
  $d r D $.
  $d j ph $.
  $d k ph $.
  $( Convert the existence of a common radius to an eventual assertion. $)
  rmrtevent $p |- ( A C_ CC -> ( E. r e. RR+ A. z e. A ( z ( ball ` ( abs o. -
    ) ) r ) C_ D -> E. j e. NN A. k e. ( ZZ>= ` j ) A. m e. ( ZZ>= ` k ) A. z
    e. A ( z ( ball ` ( abs o. - ) ) ( 1 / k ) ) C_ D ) ) $=
    cA cc wss vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz cA wral vz cv c1
      vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz
      cfv wral vk vj cv cuz cfv wral vj cn wrex vr crp cA cc wss vr cv crp
      wcel wa vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz cA wral wa vz cA
      cD vr cv vj vk vm cA cc wss vr cv crp wcel wa cA cc wss vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz cA wral cA cc wss cA cc wss vr cv crp
      wcel cA cc wss id adantr adantr cA cc wss vr cv crp wcel wa vr cv crp
      wcel vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz cA wral cA cc wss
      vr cv crp wcel simpr adantr cA cc wss vr cv crp wcel wa vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz cA wral simpr rmrtsmallevent rexlimdva2
      $.
$}

${
  $d j k m z r $.
  $d j A $.
  $d j D $.
  $d k A $.
  $d k D $.
  $d m A $.
  $d m D $.
  $d z A $.
  $d z D $.
  $d r A $.
  $d r D $.
  $d j ph $.
  $d k ph $.
  rmrteventrad.h $e |- ( ph -> E. j e. NN A. k e. ( ZZ>= ` j ) A. m e. ( ZZ>=
    ` k ) A. z e. A ( z ( ball ` ( abs o. - ) ) ( 1 / k ) ) C_ D ) $.
  $( A single index on the reciprocal tail gives a uniform positive radius,
    including when the centers form the empty set. $)
  rmrteventrad $p |- ( ph -> E. r e. RR+ A. z e. A ( z ( ball ` ( abs o. - ) )
    r ) C_ D ) $=
    wph vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm
      vk cv cuz cfv wral vk vj cv cuz cfv wral vz cv vr cv cabs cmin ccom cbl
      cfv co cD wss vz cA wral vr crp wrex vj cn wph vj cv cn wcel wa vz cv c1
      vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz
      cfv wral vk vj cv cuz cfv wral wa vz cv vr cv cabs cmin ccom cbl cfv co
      cD wss vz cA wral vr crp wrex vk vj cv cuz cfv wral vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz cA wral vr crp wrex wph vj cv cn wcel wa
      vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk
      cv cuz cfv wral vk vj cv cuz cfv wral wa vz cv vr cv cabs cmin ccom cbl
      cfv co cD wss vz cA wral vr crp wrex vk vj cv cuz cfv wph vj cv cn wcel
      wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm
      vk cv cuz cfv wral vk vj cv cuz cfv wral vk wph vj cv cn wcel wa vk nfv
      vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk
      cv cuz cfv wral vk vj cv cuz cfv nfra1 nfan wph vj cv cn wcel wa vz cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vz cv
      vr cv cabs cmin ccom cbl cfv co cD wss vz cA wral vz cv c1 vk cv cdiv co
      cabs cmin ccom cbl cfv co cD wss vz cA wral vr c1 vk cv cdiv co crp vr
      cv c1 vk cv cdiv co wceq vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz
      cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA vr cv c1 vk
      cv cdiv co wceq vz cv vr cv cabs cmin ccom cbl cfv co vz cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co cD vr cv c1 vk cv cdiv co vz cv cabs
      cmin ccom cbl cfv oveq2 sseq1d ralbidv wph vj cv cn wcel wa vz cv c1 vk
      cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv
      wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa c1 vk cv c1
      crp wcel wph vj cv cn wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl
      cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa
      vk cv vj cv cuz cfv wcel wa 1rp a1i wph vj cv cn wcel wa vz cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv
      wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vk cv wph vj
      cv cn wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz
      cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz
      cfv wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel vk cv cn wcel wph vj
      cv cn wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz
      cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa vj cv cn wcel vk
      cv vj cv cuz cfv wcel wph vj cv cn wcel wa vj cv cn wcel vz cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv
      wral vk vj cv cuz cfv wral wph vj cv cn wcel simpr adantr adantr wph vj
      cv cn wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz
      cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz
      cfv wcel simpr vk cv vj cv eluznn syl2anc nnrpd rpdivcld wph vj cv cn
      wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA
      wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv
      wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA
      wral vm vk cv cuz cfv wral vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv
      co cD wss vz cA wral wph vj cv cn wcel wa vz cv c1 vk cv cdiv co cabs
      cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv
      cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vz cv c1 vk cv cdiv co cabs
      cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv
      cuz cfv wral vk cv vj cv cuz cfv wcel vz cv c1 vk cv cdiv co cabs cmin
      ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral wph vj cv cn
      wcel wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA
      wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wa vz cv c1 vk cv cdiv
      co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk
      vj cv cuz cfv wral vk cv vj cv cuz cfv wcel wph vj cv cn wcel wa vz cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral simpr adantr wph vj cv cn wcel wa vz
      cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel simpr vz
      cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral vz cv c1 vk cv cdiv co cabs cmin ccom
      cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv vz
      cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral id r19.21bi syl2anc wph vj cv cn wcel
      wa vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm
      vk cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa
      vk cv cuz cfv c0 wne vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD
      wss vz cA wral vm vk cv cuz cfv wral vz cv c1 vk cv cdiv co cabs cmin
      ccom cbl cfv co cD wss vz cA wral wi wph vj cv cn wcel wa vz cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv
      wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vk cv cz wcel
      vk cv cuz cfv c0 wne wph vj cv cn wcel wa vz cv c1 vk cv cdiv co cabs
      cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv
      cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vk cv wph vj cv cn wcel wa
      vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk
      cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel wa vj
      cv cn wcel vk cv vj cv cuz cfv wcel vk cv cn wcel wph vj cv cn wcel wa
      vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk
      cv cuz cfv wral vk vj cv cuz cfv wral wa vj cv cn wcel vk cv vj cv cuz
      cfv wcel wph vj cv cn wcel wa vj cv cn wcel vz cv c1 vk cv cdiv co cabs
      cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv
      cuz cfv wral wph vj cv cn wcel simpr adantr adantr wph vj cv cn wcel wa
      vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk
      cv cuz cfv wral vk vj cv cuz cfv wral wa vk cv vj cv cuz cfv wcel simpr
      vk cv vj cv eluznn syl2anc nnzd vk cv uzn0bi sylibr vz cv c1 vk cv cdiv
      co cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv rspn0
      syl mpd rspcedvdw ralrimia wph vj cv cn wcel wa vz cv c1 vk cv cdiv co
      cabs cmin ccom cbl cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj
      cv cuz cfv wral wa vj cv cuz cfv c0 wne vz cv vr cv cabs cmin ccom cbl
      cfv co cD wss vz cA wral vr crp wrex vk vj cv cuz cfv wral vz cv vr cv
      cabs cmin ccom cbl cfv co cD wss vz cA wral vr crp wrex wi wph vj cv cn
      wcel wa vj cv cuz cfv c0 wne vz cv c1 vk cv cdiv co cabs cmin ccom cbl
      cfv co cD wss vz cA wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral wph
      vj cv cn wcel wa vj cv cz wcel vj cv cuz cfv c0 wne wph vj cv cn wcel wa
      vj cv wph vj cv cn wcel simpr nnzd vj cv uzn0bi sylibr adantr vz cv vr
      cv cabs cmin ccom cbl cfv co cD wss vz cA wral vr crp wrex vk vj cv cuz
      cfv rspn0 syl mpd rmrteventrad.h r19.29a $.
$}

${
  $d v z r j k m $.
  $d v S $.
  $d v D $.
  $d z S $.
  $d z D $.
  $d r S $.
  $d r D $.
  $d j S $.
  $d j D $.
  $d k S $.
  $d k D $.
  $d m S $.
  $d m D $.
  $d j ph $.
  $d k ph $.
  $d m ph $.
  rmrtunionrad.1 $e |- ( ph -> S e. Fin ) $.
  rmrtunionrad.2 $e |- ( ph -> U. S C_ CC ) $.
  rmrtunionrad.3 $e |- ( ph -> A. v e. S E. r e. RR+ A. z e. v ( z ( ball ` (
    abs o. - ) ) r ) C_ D ) $.
  $( A finite cover with one radius per patch admits a common radius. The
    empty cover is allowed. $)
  rmrtunionrad $p |- ( ph -> E. r e. RR+ A. z e. U. S ( z ( ball ` ( abs o. -
    ) ) r ) C_ D ) $=
    wph vz cS cuni cD vj vk vm vr wph vz cv c1 vk cv cdiv co cabs cmin ccom
      cbl cfv co cD wss vz vv cS vj vk vm rmrtunionrad.1 wph vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz vv cv wral vr crp wrex vv cS wral vz cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz vv cv wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral vj cn wrex vv cS wral rmrtunionrad.3
      wph cS cuni cc wss vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz vv cv
      wral vr crp wrex vv cS wral vz cv c1 vk cv cdiv co cabs cmin ccom cbl
      cfv co cD wss vz vv cv wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral
      vj cn wrex vv cS wral wi rmrtunionrad.2 cS cuni cc wss vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz vv cv wral vr crp wrex vz cv c1 vk cv
      cdiv co cabs cmin ccom cbl cfv co cD wss vz vv cv wral vm vk cv cuz cfv
      wral vk vj cv cuz cfv wral vj cn wrex wi vv cS wral vz cv vr cv cabs
      cmin ccom cbl cfv co cD wss vz vv cv wral vr crp wrex vv cS wral vz cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz vv cv wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral vj cn wrex vv cS wral wi cS cuni cc
      wss vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz vv cv wral vr crp
      wrex vz cv c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz vv cv
      wral vm vk cv cuz cfv wral vk vj cv cuz cfv wral vj cn wrex wi vv cS cS
      cuni cc wss vv cv cS wcel wa vv cv cc wss vz cv vr cv cabs cmin ccom cbl
      cfv co cD wss vz vv cv wral vr crp wrex vz cv c1 vk cv cdiv co cabs cmin
      ccom cbl cfv co cD wss vz vv cv wral vm vk cv cuz cfv wral vk vj cv cuz
      cfv wral vj cn wrex wi cS cuni cc wss vv cv cS wcel wa vv cv cS cuni cc
      cS cuni cc wss vv cv cS wcel wa vv cv cS wcel vv cv cS cuni wss cS cuni
      cc wss vv cv cS wcel simpr vv cv cS elssuni syl cS cuni cc wss vv cv cS
      wcel simpl sstrd vz vv cv cD vj vk vm vr rmrtevent syl ralrimiva vz cv
      vr cv cabs cmin ccom cbl cfv co cD wss vz vv cv wral vr crp wrex vz cv
      c1 vk cv cdiv co cabs cmin ccom cbl cfv co cD wss vz vv cv wral vm vk cv
      cuz cfv wral vk vj cv cuz cfv wral vj cn wrex vv cS ralim syl syl mpd
      rmrtfincau rmrteventrad $.
$}

${
  $d d r z v $.
  $d d A $.
  $d d B $.
  $d d F $.
  $d d S $.
  $d r A $.
  $d r B $.
  $d r F $.
  $d r S $.
  $d z A $.
  $d z B $.
  $d z F $.
  $d z S $.
  $d v A $.
  $d v B $.
  $d v F $.
  $d v S $.
  rmrtassemble.1 $e |- ( ph -> S e. Fin ) $.
  rmrtassemble.2 $e |- ( ph -> F : S --> ~P A ) $.
  rmrtassemble.3 $e |- ( ph -> B = U. S ) $.
  rmrtassemble.4 $e |- ( ph -> B C_ CC ) $.
  rmrtassemble.5 $e |- ( ph -> A. v e. S ( ( ( TopOpen ` CCfld ) |`t ( F ` v )
    ) e. Comp /\ E. r e. RR+ A. z e. v ( z ( ball ` ( abs o. - ) ) r ) C_ ( F
    ` v ) ) ) $.
  $( The finite union of compact patches is compact, is contained in the
    source and has a common positive radius. $)
  rmrtassemble $p |- ( ph -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e.
    Comp /\ E. r e. RR+ A. z e. B ( z ( ball ` ( abs o. - ) ) r ) C_ d ) ) $=
    wph ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom
      cbl cfv co vd cv wss vz cB wral vr crp wrex wa ccnfld ctopn cfv cF crn
      cuni crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co cF crn
      cuni wss vz cB wral vr crp wrex wa vd cF crn cuni cA cpw vd cv cF crn
      cuni wceq ccnfld ctopn cfv vd cv crest co ccmp wcel ccnfld ctopn cfv cF
      crn cuni crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv
      wss vz cB wral vr crp wrex vz cv vr cv cabs cmin ccom cbl cfv co cF crn
      cuni wss vz cB wral vr crp wrex vd cv cF crn cuni wceq ccnfld ctopn cfv
      vd cv crest co ccnfld ctopn cfv cF crn cuni crest co ccmp vd cv cF crn
      cuni ccnfld ctopn cfv crest oveq2 eleq1d vd cv cF crn cuni wceq vz cv vr
      cv cabs cmin ccom cbl cfv co vd cv wss vz cB wral vz cv vr cv cabs cmin
      ccom cbl cfv co cF crn cuni wss vz cB wral vr crp vd cv cF crn cuni wceq
      vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cv vr cv cabs cmin
      ccom cbl cfv co cF crn cuni wss vz cB vd cv cF crn cuni vz cv vr cv cabs
      cmin ccom cbl cfv co sseq2 ralbidv rexbidv anbi12d wph cF crn cuni cA
      cvv wph cF crn cvv wcel cF crn cuni cvv wcel wph cF cvv wcel cF crn cvv
      wcel wph cS cF cfn wph cS cA cpw cF rmrtassemble.2 ffnd rmrtassemble.1
      fnexd cF cvv rnexg syl cF crn cvv uniexg syl wph vv cS vv cv cF cfv ciun
      cA wss cF crn cuni cA wss wph vv cv cF cfv cA wss vv cS wral vv cS vv cv
      cF cfv ciun cA wss wph cS cA cpw cF wf vv cv cF cfv cA wss vv cS wral
      rmrtassemble.2 cS cA cpw cF wf vv cv cF cfv cA wss vv cS cS cA cpw cF wf
      vv cv cS wcel wa vv cv cF cfv cA cpw wcel vv cv cF cfv cA wss cS cA cpw
      cF wf cS cA cpw vv cv cF cS cA cpw cF wf id ffvelcdmda vv cv cF cfv cA
      elpwi syl ralrimiva syl vv cS vv cv cF cfv cA iunss sylibr wph vv cS vv
      cv cF cfv ciun cF crn cuni cA wph cF cS wfn vv cS vv cv cF cfv ciun cF
      crn cuni wceq wph cS cA cpw cF rmrtassemble.2 ffnd vv cS cF fniunfv syl
      sseq1d mpbid elpwd wph ccnfld ctopn cfv cF crn cuni crest co ccmp wcel
      vz cv vr cv cabs cmin ccom cbl cfv co cF crn cuni wss vz cB wral vr crp
      wrex wph ccnfld ctopn cfv vv cS vv cv cF cfv ciun crest co ccnfld ctopn
      cfv cF crn cuni crest co ccmp wph vv cS vv cv cF cfv ciun cF crn cuni
      ccnfld ctopn cfv crest wph cF cS wfn vv cS vv cv cF cfv ciun cF crn cuni
      wceq wph cS cA cpw cF rmrtassemble.2 ffnd vv cS cF fniunfv syl oveq2d
      wph ccnfld ctopn cfv ctop wcel cS cfn wcel ccnfld ctopn cfv vv cv cF cfv
      crest co ccmp wcel vv cS wral ccnfld ctopn cfv vv cS vv cv cF cfv ciun
      crest co ccmp wcel ccnfld ctopn cfv ctop wcel wph ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop a1i rmrtassemble.1 wph ccnfld ctopn cfv
      vv cv cF cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv
      cv cF cfv wss vz vv cv wral vr crp wrex wa vv cS wral ccnfld ctopn cfv
      vv cv cF cfv crest co ccmp wcel vv cS wral rmrtassemble.5 ccnfld ctopn
      cfv vv cv cF cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv
      co vv cv cF cfv wss vz vv cv wral vr crp wrex wa ccnfld ctopn cfv vv cv
      cF cfv crest co ccmp wcel vv cS ccnfld ctopn cfv vv cv cF cfv crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv cF cfv wss vz vv
      cv wral vr crp wrex simpl ralimi syl vv cS vv cv cF cfv ccnfld ctopn cfv
      cc unicntop fiuncmp syl3anc eqeltrrd wph vz cv vr cv cabs cmin ccom cbl
      cfv co cF crn cuni wss vz cB wral vr crp wrex vz cv vr cv cabs cmin ccom
      cbl cfv co cF crn cuni wss vz cS cuni wral vr crp wrex wph vz vv cF crn
      cuni cS vr rmrtassemble.1 wph cB cc wss cS cuni cc wss rmrtassemble.4
      wph cB cS cuni wceq cB cc wss cS cuni cc wss wb rmrtassemble.3 cB cS
      cuni cc sseq1 syl mpbid wph ccnfld ctopn cfv vv cv cF cfv crest co ccmp
      wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv cF cfv wss vz vv cv
      wral vr crp wrex wa vv cS wral vz cv vr cv cabs cmin ccom cbl cfv co cF
      crn cuni wss vz vv cv wral vr crp wrex vv cS wral rmrtassemble.5 ccnfld
      ctopn cfv vv cv cF cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl
      cfv co vv cv cF cfv wss vz vv cv wral vr crp wrex wa vz cv vr cv cabs
      cmin ccom cbl cfv co cF crn cuni wss vz vv cv wral vr crp wrex vv cS
      ccnfld ctopn cfv vv cv cF cfv crest co ccmp wcel vz cv vr cv cabs cmin
      ccom cbl cfv co vv cv cF cfv wss vz vv cv wral vr crp wrex wa vz cv vr
      cv cabs cmin ccom cbl cfv co vv cv cF cfv wss vz vv cv wral vr crp wrex
      vz cv vr cv cabs cmin ccom cbl cfv co cF crn cuni wss vz vv cv wral vr
      crp wrex ccnfld ctopn cfv vv cv cF cfv crest co ccmp wcel vz cv vr cv
      cabs cmin ccom cbl cfv co vv cv cF cfv wss vz vv cv wral vr crp wrex
      simpr vz cv vr cv cabs cmin ccom cbl cfv co vv cv cF cfv wss vz vv cv
      wral vz cv vr cv cabs cmin ccom cbl cfv co cF crn cuni wss vz vv cv wral
      vr crp vz cv vr cv cabs cmin ccom cbl cfv co vv cv cF cfv wss vz cv vr
      cv cabs cmin ccom cbl cfv co cF crn cuni wss vz vv cv vz cv vr cv cabs
      cmin ccom cbl cfv co vv cv cF cfv wss vv cv cF cfv cF crn cuni wss vz cv
      vr cv cabs cmin ccom cbl cfv co cF crn cuni wss cF vv cv fvssunirn vz cv
      vr cv cabs cmin ccom cbl cfv co vv cv cF cfv cF crn cuni sstr2 mpi
      ralimi reximi syl ralimi syl rmrtunionrad wph cB cS cuni wceq vz cv vr
      cv cabs cmin ccom cbl cfv co cF crn cuni wss vz cB wral vr crp wrex vz
      cv vr cv cabs cmin ccom cbl cfv co cF crn cuni wss vz cS cuni wral vr
      crp wrex wb rmrtassemble.3 cB cS cuni wceq vz cv vr cv cabs cmin ccom
      cbl cfv co cF crn cuni wss vz cB wral vz cv vr cv cabs cmin ccom cbl cfv
      co cF crn cuni wss vz cS cuni wral vr crp cB cS cuni wceq vz cv vr cv
      cabs cmin ccom cbl cfv co cF crn cuni wss vz cB cS cuni cB cS cuni wceq
      id raleqdv rexbidv syl mpbird jca rspcedvdw $.
$}

${
  $d r z d v $.
  $d r X $.
  $d r A $.
  $d r B $.
  $d r D $.
  $d r R $.
  $d z X $.
  $d z A $.
  $d z B $.
  $d z D $.
  $d z R $.
  $d d X $.
  $d d A $.
  $d d B $.
  $d d D $.
  $d d R $.
  $d v X $.
  $d v A $.
  $d v B $.
  $d v D $.
  $d v R $.
  $d z ph $.
  rmrtballpatch.1 $e |- ( ph -> B C_ CC ) $.
  rmrtballpatch.2 $e |- ( ph -> X e. B ) $.
  rmrtballpatch.3 $e |- ( ph -> R e. RR+ ) $.
  rmrtballpatch.4 $e |- ( ph -> D e. ~P A ) $.
  rmrtballpatch.5 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t D ) e. Comp ) $.
  rmrtballpatch.6 $e |- ( ph -> ( X ( ball ` ( abs o. - ) ) R ) C_ D ) $.
  $( Intersect the half disk with the original compact set to get a relative
    open patch. The larger disk contains all disks of half radius centered in
    this patch. $)
  rmrtballpatch $p |- ( ph -> E. v e. ( ( TopOpen ` CCfld ) |`t B ) ( X e. v
    /\ E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e. Comp /\ E. r e. RR+ A.
    z e. v ( z ( ball ` ( abs o. - ) ) r ) C_ d ) ) ) $=
    wph cX vv cv wcel ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv
      cabs cmin ccom cbl cfv co vd cv wss vz vv cv wral vr crp wrex wa vd cA
      cpw wrex wa cX cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wcel
      ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl
      cfv co vd cv wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin
      wral vr crp wrex wa vd cA cpw wrex wa vv cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co cB cin ccnfld ctopn cfv cB crest co vv cv cX cR c2 cdiv co
      cabs cmin ccom cbl cfv co cB cin wceq cX vv cv wcel cX cX cR c2 cdiv co
      cabs cmin ccom cbl cfv co cB cin wcel ccnfld ctopn cfv vd cv crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv cv wral
      vr crp wrex wa vd cA cpw wrex ccnfld ctopn cfv vd cv crest co ccmp wcel
      vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs
      cmin ccom cbl cfv co cB cin wral vr crp wrex wa vd cA cpw wrex vv cv cX
      cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin cX eleq2 vv cv cX cR c2
      cdiv co cabs cmin ccom cbl cfv co cB cin wceq ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv
      cv wral vr crp wrex wa ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv
      vr cv cabs cmin ccom cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs cmin
      ccom cbl cfv co cB cin wral vr crp wrex wa vd cA cpw vv cv cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co cB cin wceq vz cv vr cv cabs cmin ccom cbl
      cfv co vd cv wss vz vv cv wral vr crp wrex vz cv vr cv cabs cmin ccom
      cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB
      cin wral vr crp wrex ccnfld ctopn cfv vd cv crest co ccmp wcel vv cv cX
      cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wceq vz cv vr cv cabs
      cmin ccom cbl cfv co vd cv wss vz vv cv wral vz cv vr cv cabs cmin ccom
      cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB
      cin wral vr crp vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv cv
      cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin raleq rexbidv anbi2d
      rexbidv anbi12d wph ccnfld ctopn cfv ctop wcel cB cvv wcel cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel cX cR c2 cdiv co cabs
      cmin ccom cbl cfv co cB cin ccnfld ctopn cfv cB crest co wcel ccnfld
      ctopn cfv ctop wcel wph ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop
      a1i wph cB cc cvv cc cvv wcel wph cnex a1i rmrtballpatch.1 ssexd wph cX
      cR c2 cdiv co wph cB cc cX rmrtballpatch.1 rmrtballpatch.2 sseldd wph cR
      rmrtballpatch.3 rphalfcld rmanbop cX cR c2 cdiv co cabs cmin ccom cbl
      cfv co cB ccnfld ctopn cfv ctop cvv elrestr syl3anc wph cX cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co cB cin wcel ccnfld ctopn cfv vd cv crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cX cR c2
      cdiv co cabs cmin ccom cbl cfv co cB cin wral vr crp wrex wa vd cA cpw
      wrex wph cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cX wph cX cR c2
      cdiv co wph cB cc cX rmrtballpatch.1 rmrtballpatch.2 sseldd wph cR
      rmrtballpatch.3 rphalfcld rmanbctr rmrtballpatch.2 elind wph ccnfld
      ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co
      vd cv wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wral vr
      crp wrex wa ccnfld ctopn cfv cD crest co ccmp wcel vz cv vr cv cabs cmin
      ccom cbl cfv co cD wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB
      cin wral vr crp wrex wa vd cD cA cpw vd cv cD wceq ccnfld ctopn cfv vd
      cv crest co ccmp wcel ccnfld ctopn cfv cD crest co ccmp wcel vz cv vr cv
      cabs cmin ccom cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co cB cin wral vr crp wrex vz cv vr cv cabs cmin ccom cbl cfv co
      cD wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wral vr crp
      wrex vd cv cD wceq ccnfld ctopn cfv vd cv crest co ccnfld ctopn cfv cD
      crest co ccmp vd cv cD ccnfld ctopn cfv crest oveq2 eleq1d vd cv cD wceq
      vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cX cR c2 cdiv co cabs
      cmin ccom cbl cfv co cB cin wral vz cv vr cv cabs cmin ccom cbl cfv co
      cD wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wral vr crp
      vd cv cD wceq vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cv vr
      cv cabs cmin ccom cbl cfv co cD wss vz cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co cB cin vd cv cD vz cv vr cv cabs cmin ccom cbl cfv co sseq2
      ralbidv rexbidv anbi12d rmrtballpatch.4 wph ccnfld ctopn cfv cD crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co cB cin wral vr crp wrex rmrtballpatch.5 wph
      vz cv vr cv cabs cmin ccom cbl cfv co cD wss vz cX cR c2 cdiv co cabs
      cmin ccom cbl cfv co cB cin wral vz cv cR c2 cdiv co cabs cmin ccom cbl
      cfv co cD wss vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wral
      vr cR c2 cdiv co crp vr cv cR c2 cdiv co wceq vz cv vr cv cabs cmin ccom
      cbl cfv co cD wss vz cv cR c2 cdiv co cabs cmin ccom cbl cfv co cD wss
      vz cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin vr cv cR c2 cdiv co
      wceq vz cv vr cv cabs cmin ccom cbl cfv co vz cv cR c2 cdiv co cabs cmin
      ccom cbl cfv co cD vr cv cR c2 cdiv co vz cv cabs cmin ccom cbl cfv
      oveq2 sseq1d ralbidv wph cR rmrtballpatch.3 rphalfcld wph vz cv cR c2
      cdiv co cabs cmin ccom cbl cfv co cD wss vz cX cR c2 cdiv co cabs cmin
      ccom cbl cfv co cB cin wph vz cv cX cR c2 cdiv co cabs cmin ccom cbl cfv
      co cB cin wcel wa vz cv cR c2 cdiv co cabs cmin ccom cbl cfv co cX cR
      cabs cmin ccom cbl cfv co cD wph vz cv cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co cB cin wcel wa cR cX vz cv wph cX cc wcel vz cv cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co cB cin wcel wph cB cc cX rmrtballpatch.1
      rmrtballpatch.2 sseldd adantr wph cR crp wcel vz cv cX cR c2 cdiv co
      cabs cmin ccom cbl cfv co cB cin wcel rmrtballpatch.3 adantr wph vz cv
      cX cR c2 cdiv co cabs cmin ccom cbl cfv co cB cin wcel wa cX cR c2 cdiv
      co cabs cmin ccom cbl cfv co cB vz cv wph vz cv cX cR c2 cdiv co cabs
      cmin ccom cbl cfv co cB cin wcel simpr elin1d rmrthalfdisk wph cX cR
      cabs cmin ccom cbl cfv co cD wss vz cv cX cR c2 cdiv co cabs cmin ccom
      cbl cfv co cB cin wcel rmrtballpatch.6 adantr sstrd ralrimiva rspcedvdw
      jca rspcedvdw jca rspcedvdw $.
$}

${
  $d r z d v l t w $.
  $d r X $.
  $d r A $.
  $d r B $.
  $d z X $.
  $d z A $.
  $d z B $.
  $d d X $.
  $d d A $.
  $d d B $.
  $d v X $.
  $d v A $.
  $d v B $.
  $d l X $.
  $d l A $.
  $d l B $.
  $d t X $.
  $d t A $.
  $d t B $.
  $d w X $.
  $d w A $.
  $d w B $.
  $d z ph $.
  $d l ph $.
  $d t ph $.
  $d w ph $.
  rmrtopenpatch.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtopenpatch.2 $e |- ( ph -> B C_ CC ) $.
  rmrtopenpatch.3 $e |- ( ph -> X e. B ) $.
  rmrtopenpatch.4 $e |- ( ph -> B C_ A ) $.
  $( Use local compactness and an interior disk to produce one suitable patch
    at a time. $)
  rmrtopenpatch $p |- ( ph -> E. v e. ( ( TopOpen ` CCfld ) |`t B ) ( X e. v
    /\ E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e. Comp /\ E. r e. RR+ A.
    z e. v ( z ( ball ` ( abs o. - ) ) r ) C_ d ) ) ) $=
    wph cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp
      wcel w3a vw ccnfld ctopn cfv wrex vl cA cpw wrex cX vv cv wcel ccnfld
      ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co
      vd cv wss vz vv cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn
      cfv cB crest co wrex wph ccnfld ctopn cfv ccmp cnlly wcel cA ccnfld
      ctopn cfv wcel cX cA wcel cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel w3a vw ccnfld ctopn cfv wrex vl cA cpw wrex
      ccnfld ctopn cfv ccmp cnlly wcel wph ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnllycmp a1i rmrtopenpatch.1 wph cB cA cX rmrtopenpatch.4
      rmrtopenpatch.3 sseldd vw ccmp cX cA ccnfld ctopn cfv vl nlly2i syl3anc
      wph cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp
      wcel w3a vw ccnfld ctopn cfv wrex cX vv cv wcel ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv
      cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn cfv cB crest co
      wrex vl cA cpw wph vl cv cA cpw wcel wa cX vw cv wcel vw cv vl cv wss
      ccnfld ctopn cfv vl cv crest co ccmp wcel w3a cX vv cv wcel ccnfld ctopn
      cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv
      wss vz vv cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn cfv
      cB crest co wrex vw ccnfld ctopn cfv wph vl cv cA cpw wcel wa vw cv
      ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel w3a wa cX vt cv cabs cmin ccom cbl cfv co vw cv
      wss cX vv cv wcel ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv
      cabs cmin ccom cbl cfv co vd cv wss vz vv cv wral vr crp wrex wa vd cA
      cpw wrex wa vv ccnfld ctopn cfv cB crest co wrex vt crp wph vl cv cA cpw
      wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss
      ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv crp wcel wa cX vt
      cv cabs cmin ccom cbl cfv co vw cv wss wa vz vv cA cB vl cv vt cv cX vr
      vd wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel
      vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv
      crp wcel wa cB cc wss cX vt cv cabs cmin ccom cbl cfv co vw cv wss wph
      vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv
      vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa cB cc wss vt
      cv crp wcel wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cB
      cc wss cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co
      ccmp wcel w3a wph vl cv cA cpw wcel wa cB cc wss vw cv ccnfld ctopn cfv
      wcel wph cB cc wss vl cv cA cpw wcel rmrtopenpatch.2 adantr adantr
      adantr adantr adantr wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv
      wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co
      ccmp wcel w3a wa vt cv crp wcel wa cX cB wcel cX vt cv cabs cmin ccom
      cbl cfv co vw cv wss wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv
      wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co
      ccmp wcel w3a wa cX cB wcel vt cv crp wcel wph vl cv cA cpw wcel wa vw
      cv ccnfld ctopn cfv wcel wa cX cB wcel cX vw cv wcel vw cv vl cv wss
      ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wph vl cv cA cpw wcel wa
      cX cB wcel vw cv ccnfld ctopn cfv wcel wph cX cB wcel vl cv cA cpw wcel
      rmrtopenpatch.3 adantr adantr adantr adantr adantr wph vl cv cA cpw wcel
      wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld
      ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv crp wcel wa vt cv crp
      wcel cX vt cv cabs cmin ccom cbl cfv co vw cv wss wph vl cv cA cpw wcel
      wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld
      ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv crp wcel simpr adantr
      wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw
      cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv crp
      wcel wa vl cv cA cpw wcel cX vt cv cabs cmin ccom cbl cfv co vw cv wss
      wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw
      cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa vl cv cA
      cpw wcel vt cv crp wcel wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv
      wcel wa vl cv cA cpw wcel cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel w3a wph vl cv cA cpw wcel wa vl cv cA cpw wcel
      vw cv ccnfld ctopn cfv wcel wph vl cv cA cpw wcel simpr adantr adantr
      adantr adantr wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX
      vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a
      wa vt cv crp wcel wa ccnfld ctopn cfv vl cv crest co ccmp wcel cX vt cv
      cabs cmin ccom cbl cfv co vw cv wss wph vl cv cA cpw wcel wa vw cv
      ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel w3a wa ccnfld ctopn cfv vl cv crest co ccmp
      wcel vt cv crp wcel wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel
      wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp
      wcel w3a wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest
      co ccmp wcel wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX
      vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a
      simpr simp3d adantr adantr wph vl cv cA cpw wcel wa vw cv ccnfld ctopn
      cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest
      co ccmp wcel w3a wa vt cv crp wcel wa cX vt cv cabs cmin ccom cbl cfv co
      vw cv wss wa cX vt cv cabs cmin ccom cbl cfv co vw cv vl cv wph vl cv cA
      cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss
      ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa vt cv crp wcel wa cX vt
      cv cabs cmin ccom cbl cfv co vw cv wss simpr wph vl cv cA cpw wcel wa vw
      cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn
      cfv vl cv crest co ccmp wcel w3a wa vt cv crp wcel wa vw cv vl cv wss cX
      vt cv cabs cmin ccom cbl cfv co vw cv wss wph vl cv cA cpw wcel wa vw cv
      ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel w3a wa vw cv vl cv wss vt cv crp wcel wph vl cv
      cA cpw wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv
      wss ccnfld ctopn cfv vl cv crest co ccmp wcel w3a wa cX vw cv wcel vw cv
      vl cv wss ccnfld ctopn cfv vl cv crest co ccmp wcel wph vl cv cA cpw
      wcel wa vw cv ccnfld ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss
      ccnfld ctopn cfv vl cv crest co ccmp wcel w3a simpr simp2d adantr adantr
      sstrd rmrtballpatch wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv wcel
      wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co ccmp
      wcel w3a wa vw cv cX vt wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv
      wcel wa vw cv ccnfld ctopn cfv wcel cX vw cv wcel vw cv vl cv wss ccnfld
      ctopn cfv vl cv crest co ccmp wcel w3a wph vl cv cA cpw wcel wa vw cv
      ccnfld ctopn cfv wcel simpr adantr wph vl cv cA cpw wcel wa vw cv ccnfld
      ctopn cfv wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv
      crest co ccmp wcel w3a wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv
      vl cv crest co ccmp wcel wph vl cv cA cpw wcel wa vw cv ccnfld ctopn cfv
      wcel wa cX vw cv wcel vw cv vl cv wss ccnfld ctopn cfv vl cv crest co
      ccmp wcel w3a simpr simp1d rmrtball r19.29a rexlimdva2 rexlimdva mpd $.
$}

${
  $d r z d v x s f $.
  $d r A $.
  $d r B $.
  $d z A $.
  $d z B $.
  $d d A $.
  $d d B $.
  $d v A $.
  $d v B $.
  $d x A $.
  $d x B $.
  $d s A $.
  $d s B $.
  $d f A $.
  $d f B $.
  $d z ph $.
  $d x ph $.
  $d s ph $.
  $d f ph $.
  rmrtcompact.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtcompact.2 $e |- ( ph -> B C_ A ) $.
  rmrtcompact.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  $( A finite subcover allows the local compact witnesses to be joined. $)
  rmrtcompact0 $p |- ( ph -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e.
    Comp /\ E. r e. RR+ A. z e. B ( z ( ball ` ( abs o. - ) ) r ) C_ d ) ) $=
    wph ccnfld ctopn cfv cB crest co cuni vs cv cuni wceq vs cv cA cpw vf cv
      wf ccnfld ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs
      cmin ccom cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv
      vs cv wral wa vf wex wa vs ccnfld ctopn cfv cB crest co cpw cfn cin wrex
      ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl
      cfv co vd cv wss vz cB wral vr crp wrex wa vd cA cpw wrex wph ccnfld
      ctopn cfv cB crest co ccmp wcel vx cv vv cv wcel ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv
      cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn cfv cB crest co
      wrex vx ccnfld ctopn cfv cB crest co cuni wral ccnfld ctopn cfv cB crest
      co cuni vs cv cuni wceq vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf
      cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf
      cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv wral wa vf wex wa vs
      ccnfld ctopn cfv cB crest co cpw cfn cin wrex rmrtcompact.3 wph vx cv vv
      cv wcel ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin
      ccom cbl cfv co vd cv wss vz vv cv wral vr crp wrex wa vd cA cpw wrex wa
      vv ccnfld ctopn cfv cB crest co wrex vx cB wral vx cv vv cv wcel ccnfld
      ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co
      vd cv wss vz vv cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn
      cfv cB crest co wrex vx ccnfld ctopn cfv cB crest co cuni wral wph vx cv
      vv cv wcel ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs
      cmin ccom cbl cfv co vd cv wss vz vv cv wral vr crp wrex wa vd cA cpw
      wrex wa vv ccnfld ctopn cfv cB crest co wrex vx cB wph vx cv cB wcel wa
      vz vv cA cB vx cv vr vd wph cA ccnfld ctopn cfv wcel vx cv cB wcel
      rmrtcompact.1 adantr wph cB cc wss vx cv cB wcel wph cB cA cc
      rmrtcompact.2 wph ccnfld ctopn cfv cc ctopon cfv wcel cA ccnfld ctopn
      cfv wcel cA cc wss ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon
      rmrtcompact.1 cA ccnfld ctopn cfv cc toponss sylancr sstrd adantr wph vx
      cv cB wcel simpr wph cB cA wss vx cv cB wcel rmrtcompact.2 adantr
      rmrtopenpatch ralrimiva wph vx cv vv cv wcel ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz vv
      cv wral vr crp wrex wa vd cA cpw wrex wa vv ccnfld ctopn cfv cB crest co
      wrex vx cB ccnfld ctopn cfv cB crest co cuni wph ccnfld ctopn cfv ctop
      wcel cB cc wss cB ccnfld ctopn cfv cB crest co cuni wceq ccnfld ctopn
      cfv ccnfld ctopn cfv eqid cnfldtop wph cB cA cc rmrtcompact.2 wph ccnfld
      ctopn cfv cc ctopon cfv wcel cA ccnfld ctopn cfv wcel cA cc wss ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtopon rmrtcompact.1 cA ccnfld ctopn
      cfv cc toponss sylancr sstrd cB ccnfld ctopn cfv cc unicntop restuni
      sylancr raleqdv mpbid ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr
      cv cabs cmin ccom cbl cfv co vd cv wss vz vv cv wral vr crp wrex wa
      ccnfld ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs
      cmin ccom cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vx
      vv vd cA cpw vf ccnfld ctopn cfv cB crest co ccnfld ctopn cfv cB crest
      co cuni vs ccnfld ctopn cfv cB crest co cuni eqid vd cv vv cv vf cv cfv
      wceq ccnfld ctopn cfv vd cv crest co ccmp wcel ccnfld ctopn cfv vv cv vf
      cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv
      wss vz vv cv wral vr crp wrex vz cv vr cv cabs cmin ccom cbl cfv co vv
      cv vf cv cfv wss vz vv cv wral vr crp wrex vd cv vv cv vf cv cfv wceq
      ccnfld ctopn cfv vd cv crest co ccnfld ctopn cfv vv cv vf cv cfv crest
      co ccmp vd cv vv cv vf cv cfv ccnfld ctopn cfv crest oveq2 eleq1d vd cv
      vv cv vf cv cfv wceq vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz
      vv cv wral vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz
      vv cv wral vr crp vd cv vv cv vf cv cfv wceq vz cv vr cv cabs cmin ccom
      cbl cfv co vd cv wss vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv
      cfv wss vz vv cv vd cv vv cv vf cv cfv vz cv vr cv cabs cmin ccom cbl
      cfv co sseq2 ralbidv rexbidv anbi12d cmpcovf syl2anc wph ccnfld ctopn
      cfv cB crest co cuni vs cv cuni wceq vs cv cA cpw vf cv wf ccnfld ctopn
      cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl
      cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv wral wa
      vf wex wa ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs
      cmin ccom cbl cfv co vd cv wss vz cB wral vr crp wrex wa vd cA cpw wrex
      vs ccnfld ctopn cfv cB crest co cpw cfn cin wph vs cv ccnfld ctopn cfv
      cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest
      co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss
      vz vv cv wral vr crp wrex wa vv vs cv wral wa vf wex ccnfld ctopn cfv vd
      cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz
      cB wral vr crp wrex wa vd cA cpw wrex wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest
      co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss
      vz vv cv wral vr crp wrex wa vv vs cv wral wa vf wex ccnfld ctopn cfv vd
      cv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz
      cB wral vr crp wrex wa vd cA cpw wrex wi wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq wa vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv
      wss vz vv cv wral vr crp wrex wa vv vs cv wral wa ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cB
      wral vr crp wrex wa vd cA cpw wrex vf wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq wa vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv
      wss vz vv cv wral vr crp wrex wa vv vs cv wral wa ccnfld ctopn cfv vd cv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vd cv wss vz cB
      wral vr crp wrex wa vd cA cpw wrex wph vs cv ccnfld ctopn cfv cB crest
      co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv cuni wceq
      wa vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest co ccmp
      wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz vv cv
      wral vr crp wrex wa vv vs cv wral wa wa vz vv cA cB vs cv vf cv vr vd
      wph vs cv ccnfld ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn
      cfv cB crest co cuni vs cv cuni wceq wa vs cv cA cpw vf cv wf ccnfld
      ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom
      cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv
      wral wa wa ccnfld ctopn cfv cB crest co cpw cfn vs cv wph vs cv ccnfld
      ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co
      cuni vs cv cuni wceq wa vs cv ccnfld ctopn cfv cB crest co cpw cfn cin
      wcel vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz
      vv cv wral vr crp wrex wa vv vs cv wral wa wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa vs cv ccnfld ctopn cfv cB crest co cpw cfn
      cin wcel ccnfld ctopn cfv cB crest co cuni vs cv cuni wceq wph vs cv
      ccnfld ctopn cfv cB crest co cpw cfn cin wcel simpr adantr adantr elin2d
      wph vs cv ccnfld ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn
      cfv cB crest co cuni vs cv cuni wceq wa vs cv cA cpw vf cv wf ccnfld
      ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom
      cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv
      wral wa wa vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest
      co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss
      vz vv cv wral vr crp wrex wa vv vs cv wral wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq wa vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv
      crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv
      wss vz vv cv wral vr crp wrex wa vv vs cv wral wa simpr simpld wph vs cv
      ccnfld ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB
      crest co cuni vs cv cuni wceq wa vs cv cA cpw vf cv wf ccnfld ctopn cfv
      vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co
      vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv wral wa wa cB
      ccnfld ctopn cfv cB crest co cuni vs cv cuni wph vs cv ccnfld ctopn cfv
      cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq wa cB ccnfld ctopn cfv cB crest co cuni wceq vs cv cA cpw vf
      cv wf ccnfld ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv
      cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex
      wa vv vs cv wral wa wph vs cv ccnfld ctopn cfv cB crest co cpw cfn cin
      wcel wa cB ccnfld ctopn cfv cB crest co cuni wceq ccnfld ctopn cfv cB
      crest co cuni vs cv cuni wceq wph cB ccnfld ctopn cfv cB crest co cuni
      wceq vs cv ccnfld ctopn cfv cB crest co cpw cfn cin wcel wph ccnfld
      ctopn cfv ctop wcel cB cc wss cB ccnfld ctopn cfv cB crest co cuni wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop wph cB cA cc
      rmrtcompact.2 wph ccnfld ctopn cfv cc ctopon cfv wcel cA ccnfld ctopn
      cfv wcel cA cc wss ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon
      rmrtcompact.1 cA ccnfld ctopn cfv cc toponss sylancr sstrd cB ccnfld
      ctopn cfv cc unicntop restuni sylancr adantr adantr adantr wph vs cv
      ccnfld ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB
      crest co cuni vs cv cuni wceq wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest
      co ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss
      vz vv cv wral vr crp wrex wa vv vs cv wral wa wph vs cv ccnfld ctopn cfv
      cB crest co cpw cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv
      cuni wceq simpr adantr eqtrd wph vs cv ccnfld ctopn cfv cB crest co cpw
      cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv cuni wceq wa cB
      cc wss vs cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest co
      ccmp wcel vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz
      vv cv wral vr crp wrex wa vv vs cv wral wa wph vs cv ccnfld ctopn cfv cB
      crest co cpw cfn cin wcel wa cB cc wss ccnfld ctopn cfv cB crest co cuni
      vs cv cuni wceq wph cB cc wss vs cv ccnfld ctopn cfv cB crest co cpw cfn
      cin wcel wph cB cA cc rmrtcompact.2 wph ccnfld ctopn cfv cc ctopon cfv
      wcel cA ccnfld ctopn cfv wcel cA cc wss ccnfld ctopn cfv ccnfld ctopn
      cfv eqid cnfldtopon rmrtcompact.1 cA ccnfld ctopn cfv cc toponss sylancr
      sstrd adantr adantr adantr wph vs cv ccnfld ctopn cfv cB crest co cpw
      cfn cin wcel wa ccnfld ctopn cfv cB crest co cuni vs cv cuni wceq wa vs
      cv cA cpw vf cv wf ccnfld ctopn cfv vv cv vf cv cfv crest co ccmp wcel
      vz cv vr cv cabs cmin ccom cbl cfv co vv cv vf cv cfv wss vz vv cv wral
      vr crp wrex wa vv vs cv wral wa wa vs cv cA cpw vf cv wf ccnfld ctopn
      cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom cbl
      cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv wral
      wph vs cv ccnfld ctopn cfv cB crest co cpw cfn cin wcel wa ccnfld ctopn
      cfv cB crest co cuni vs cv cuni wceq wa vs cv cA cpw vf cv wf ccnfld
      ctopn cfv vv cv vf cv cfv crest co ccmp wcel vz cv vr cv cabs cmin ccom
      cbl cfv co vv cv vf cv cfv wss vz vv cv wral vr crp wrex wa vv vs cv
      wral wa simpr simprd rmrtassemble ex exlimdv ex impd rexlimdva mpd $.
$}

${
  $d r z d $.
  $d r A $.
  $d r B $.
  $d z A $.
  $d z B $.
  $d d A $.
  $d d B $.
  rmrtcompact0arg.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtcompact0arg.2 $e |- ( ph -> B C_ A ) $.
  rmrtcompact0arg.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  $( Each compact subset of an open complex set has a compact neighbourhood
    inside the open set containing a disk of a common positive radius at every
    original point. The empty subset needs no exception. $)
  rmrtcompact $p |- ( ph -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e.
    Comp /\ E. r e. RR+ A. z e. B ( z ( ball ` ( abs o. - ) ) r ) C_ d ) ) $=
    wph cA ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp
      wcel w3a ccnfld ctopn cfv vd cv crest co ccmp wcel vz cv vr cv cabs cmin
      ccom cbl cfv co vd cv wss vz cB wral vr crp wrex wa vd cA cpw wrex wph
      cA ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp
      wcel rmrtcompact0arg.1 rmrtcompact0arg.2 rmrtcompact0arg.3 3jca cA
      ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp wcel
      w3a vz cA cB vr vd cA ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv
      cB crest co ccmp wcel w3a cA ccnfld ctopn cfv wcel cB cA wss ccnfld
      ctopn cfv cB crest co ccmp wcel cA ccnfld ctopn cfv wcel cB cA wss
      ccnfld ctopn cfv cB crest co ccmp wcel w3a id simp1d cA ccnfld ctopn cfv
      wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp wcel w3a cA ccnfld
      ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp wcel cA
      ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB crest co ccmp wcel
      w3a id simp2d cA ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn cfv cB
      crest co ccmp wcel w3a cA ccnfld ctopn cfv wcel cB cA wss ccnfld ctopn
      cfv cB crest co ccmp wcel cA ccnfld ctopn cfv wcel cB cA wss ccnfld
      ctopn cfv cB crest co ccmp wcel w3a id simp3d rmrtcompact0 syl $.
$}
