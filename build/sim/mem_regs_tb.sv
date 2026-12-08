module mem_regs_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [2-1:0] addr;
  logic [8-1:0] wdata;
  logic [1-1:0] we;
  logic [8-1:0] rdata;
  logic [2-1:0] t_addr;
  logic [8-1:0] t_wdata;
  logic [1-1:0] t_we;
  logic [8-1:0] t_e_rdata;
  leaneda_examples_mem_regs dut (.clk(clk), .rst(rst), .addr(addr), .wdata(wdata), .we(we), .rdata(rdata));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("mem_regs.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h", rst_t, t_addr, t_wdata, t_we, t_e_rdata);
      if (tb_code == 5) begin
    rst = rst_t;
    addr = t_addr;
    wdata = t_wdata;
    we = t_we;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && rdata !== t_e_rdata) begin $display("MISMATCH rdata k=%0d got=%h exp=%h", tb_k, rdata, t_e_rdata); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
