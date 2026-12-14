${
  rmanhrdist.1 $e |- ( ph -> X e. CC ) $.
  rmanhrdist.2 $e |- ( ph -> Y e. CC ) $.
  $( Move the reflection from one endpoint of a distance to the other. $)
  rmanhrdist $p |- ( ph -> ( abs ` ( -u X - Y ) ) = ( abs ` ( X - -u Y ) ) )
    $=
    wph cX cneg cY cmin co cabs cfv cX cY caddc co cabs cfv cX cY cneg cmin co
      cabs cfv wph cX cY caddc co cneg cabs cfv cX cneg cY cmin co cabs cfv cX
      cY caddc co cabs cfv wph cX cY caddc co cneg cX cneg cY cmin co cabs wph
      cX cY rmanhrdist.1 rmanhrdist.2 negdi2d fveq2d wph cX cY caddc co wph cX
      cY rmanhrdist.1 rmanhrdist.2 addcld absnegd eqtr3d wph cX cY cneg cmin
      co cX cY caddc co cabs wph cX cY rmanhrdist.1 rmanhrdist.2 subnegd
      fveq2d eqtr4d $.
  rmanfar.1 $e |- ( ph -> R e. RR+ ) $.
  rmanfar.2 $e |- ( ph -> ( Y ( ball ` ( abs o. - ) ) R ) C_ B ) $.
  rmanfar.3 $e |- ( ph -> -. -u X e. B ) $.
  $( A ball about a point in the image bounds the distance from a reflected
    omitted point. $)
  rmanfar $p |- ( ph -> R <_ ( abs ` ( X - -u Y ) ) ) $=
    wph cR cX cneg cY cmin co cabs cfv cX cY cneg cmin co cabs cfv cle wph cR
      cX cneg cY cmin co cabs cfv cle wbr cX cneg cY cmin co cabs cfv cR clt
      wbr wn wph cX cneg cY cR cabs cmin ccom cbl cfv co wcel cX cneg cY cmin
      co cabs cfv cR clt wbr wph cX cneg cY cR cabs cmin ccom cbl cfv co wcel
      cX cneg cB wcel rmanfar.3 wph cY cR cabs cmin ccom cbl cfv co cB cX cneg
      rmanfar.2 sselda mtand wph cY cR cX cneg rmanhrdist.2 rmanfar.1 wph cX
      rmanhrdist.1 negcld rmanbel mtbid wph cR cX cneg cY cmin co cabs cfv wph
      cR rmanfar.1 rpred wph cX cneg cY cmin co wph cX cneg cY wph cX
      rmanhrdist.1 negcld rmanhrdist.2 subcld abscld lenltd mpbird wph cX cY
      rmanhrdist.1 rmanhrdist.2 rmanhrdist breqtrd $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d x Z $.
  $d r x $.
  $d r ph $.
  $d r A $.
  $d r H $.
  $d r Z $.
  $d r P $.
  rmanhgap.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhgap.2 $e |- ( ph -> P e. CC ) $.
  rmanhgap.3 $e |- ( ph -> -. P e. A ) $.
  rmanhgap.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhgap.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhgap.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  rmanhgap.z $e |- ( ph -> Z e. A ) $.
  $( The image of a chosen root stays a positive distance away from the
    reflection of any chosen value.  Reflect an open ball around that value
    and use disjointness of the two sheets. $)
  rmanhgap $p |- ( ph -> E. r e. RR+ A. x e. A r <_ ( abs ` ( ( H ` x ) - -u (
    H ` Z ) ) ) ) $=
    wph cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss vr crp wrex vr cv
      vx cv cH cfv cZ cH cfv cneg cmin co cabs cfv cle wbr vx cA wral vr crp
      wrex wph cabs cmin ccom cc cxmet cfv wcel cH crn ccnfld ctopn cfv wcel
      cZ cH cfv cH crn wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn
      wss vr crp wrex cabs cmin ccom cc cxmet cfv wcel wph cnxmet a1i wph vx
      cA cP cH rmanhgap.1 rmanhgap.2 rmanhgap.3 rmanhgap.4 rmanhgap.5
      rmanhgap.6 rmanhopn wph cA cZ cH wph cA cc cH rmanhgap.4 ffnd rmanhgap.z
      fnfvelrnd vr cH crn cabs cmin ccom cZ cH cfv ccnfld ctopn cfv cc ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtopn mopni2 syl3anc wph cZ cH cfv
      vr cv cabs cmin ccom cbl cfv co cH crn wss vr cv vx cv cH cfv cZ cH cfv
      cneg cmin co cabs cfv cle wbr vx cA wral vr crp wph vr cv crp wcel wa cZ
      cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss vr cv vx cv cH cfv cZ
      cH cfv cneg cmin co cabs cfv cle wbr vx cA wral wph vr cv crp wcel cZ cH
      cfv vr cv cabs cmin ccom cbl cfv co cH crn wss vr cv vx cv cH cfv cZ cH
      cfv cneg cmin co cabs cfv cle wbr vx cA wral wph vr cv crp wcel cZ cH
      cfv vr cv cabs cmin ccom cbl cfv co cH crn wss wa wa vr cv vx cv cH cfv
      cZ cH cfv cneg cmin co cabs cfv cle wbr vx cA wph vr cv crp wcel cZ cH
      cfv vr cv cabs cmin ccom cbl cfv co cH crn wss wa wa vx cv cA wcel wa cH
      crn vr cv vx cv cH cfv cZ cH cfv wph vr cv crp wcel cZ cH cfv vr cv cabs
      cmin ccom cbl cfv co cH crn wss wa wa cA cc vx cv cH wph cA cc cH wf vr
      cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss wa
      rmanhgap.4 adantr ffvelcdmda wph vr cv crp wcel cZ cH cfv vr cv cabs
      cmin ccom cbl cfv co cH crn wss wa wa cZ cH cfv cc wcel vx cv cA wcel
      wph cZ cH cfv cc wcel vr cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl
      cfv co cH crn wss wa wph cA cc cZ cH rmanhgap.4 rmanhgap.z ffvelcdmd
      adantr adantr wph vr cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv
      co cH crn wss wa wa vr cv crp wcel vx cv cA wcel wph vr cv crp wcel cZ
      cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss simprl adantr wph vr
      cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss wa wa
      cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss vx cv cA wcel wph
      vr cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss
      simprr adantr wph vr cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv
      co cH crn wss wa wa wph vx cv cA wcel vx cv cH cfv cneg cH crn wcel wn
      wph vr cv crp wcel cZ cH cfv vr cv cabs cmin ccom cbl cfv co cH crn wss
      wa simpl wph vx cA cP cH rmanhgap.1 rmanhgap.2 rmanhgap.3 rmanhgap.4
      rmanhgap.5 rmanhgap.6 rmanhmiss sylan rmanfar ralrimiva anassrs ex
      reximdva mpd $.
$}
