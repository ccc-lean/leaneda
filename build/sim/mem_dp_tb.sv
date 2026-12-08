module mem_dp_tb;
  logic clk = 0;
  logic [4-1:0] waddr;
  logic [8-1:0] wdata;
  logic [1-1:0] we;
  logic [4-1:0] raddr;
  logic [8-1:0] rdata;
  logic [4-1:0] t_waddr;
  logic [8-1:0] t_wdata;
  logic [1-1:0] t_we;
  logic [4-1:0] t_raddr;
  logic [8-1:0] t_e_rdata;
  leaneda_examples_mem_dp dut (.clk(clk), .waddr(waddr), .wdata(wdata), .we(we), .raddr(raddr), .rdata(rdata));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("mem_dp.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h", t_waddr, t_wdata, t_we, t_raddr, t_e_rdata);
      if (tb_code == 5) begin
    waddr = t_waddr;
    wdata = t_wdata;
    we = t_we;
    raddr = t_raddr;
      #1;
      tb_ok = (tb_k >= 16);
          if (tb_ok && rdata !== t_e_rdata) begin $display("MISMATCH rdata k=%0d got=%h exp=%h", tb_k, rdata, t_e_rdata); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
