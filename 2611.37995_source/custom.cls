\NeedsTeXFormat{LaTeX2e}[2003/12/01]
\ProvidesClass{custom}

\DeclareOption*{\PassOptionsToClass{\CurrentOption}{amsart}}
\ProcessOptions\relax
\PassOptionsToClass{twoside}{amasrt}
\LoadClass{amsart}
\RequirePackage{amssymb,amsmath,amscd,amsthm}
\RequirePackage[T1]{fontenc}
\RequirePackage{txfonts}
\RequirePackage{pifont}
\RequirePackage{graphicx}
\RequirePackage{xcolor}
\RequirePackage{enumerate}

\def\openSqr{[}
\def\closeSqr{]}

\newcommand\citesort{
  \RequirePackage[sort&compress]{natbib}
  \bibpunct[, \normalfont]
     {\openSqr\bgroup}{\egroup\closeSqr}{,}{n}{}{, }
}

\RequirePackage[bookmarks=false,
         colorlinks=true,urlcolor=black,
         citecolor=black,linkcolor=black,
         pdfstartview={FitH 897},
         pdfpagescrop={0 0 595.276 782.362}]{hyperref}


\def\ack{\section*{Acknowledgement}}
\def\acks{\section*{Acknowledgements}}

\endinput

